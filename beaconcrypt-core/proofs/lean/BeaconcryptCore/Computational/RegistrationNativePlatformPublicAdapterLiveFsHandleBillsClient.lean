-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-! Public candidate and total-query bills for the actual source-runtime handle client. The supplied Ready and Prepared remain the same. The accepted work cap counts every client request; the final same-world target probe is pure after interpretation and adds no coin work. Credential generation before Ready is billed separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (handleClient)
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance (sourceRuntime)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness (HPoint tposAt candsAt)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWork (qWork)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session LiveRespects)

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error Value : Type} {base : OracleSpec I}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
variable (index : Fin (budget.accept + budget.finish))
variable (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (previous : P)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
variable (qRead : Nat) (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
include respects

/-- The accepted candidate bound is reused at the exact source runtime, for every World and stop. -/
theorem cands_bound (other : QueryImpl unifSpec ProbComp) (world : CellService.World) (stop : Direction → Nat)
    (point : HPoint n source P KemSK Value)
    (supported : point ∈ support (simulateQ (CellService.impl setup.source world stop + other)
      (handleClient (sourceRuntime configuration ready.initial.created ready.initial.credential target prepared)
        index.val target bounds previous ready adversary))) :
    (candsAt budget target index point).length ≤ RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead := by
  exact RegistrationNativePlatformPublicAdapterLiveFsHandleCands.cands_bound
    (sourceRuntime configuration ready.initial.created ready.initial.credential target prepared)
    target index bounds previous ready adversary qRead respects other world stop point supported

variable (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
variable (allocation : ∀ buffer capacity, configuration.allocateJoin buffer capacity = configuration.reserveFrame capacity.val)
variable (qGenerate qSign qKeygen qEncap : Nat)
variable (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
variable (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
variable (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
  (setup.kem.encaps key)).IsTotalQueryBound qEncap)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
variable (registrationBound : ∀ previous, (configuration.reserveRegistration.run previous).IsTotalQueryBound caps.registration)
variable (peerBound : ∀ previous, (configuration.reservePeer.run previous).IsTotalQueryBound caps.peer)
variable (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
variable (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet)
include allocation signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound

/-- The actual initialized client has the accepted public work cap at every SAME Ready and Prepared. -/
theorem handle_total :
    (handleClient (sourceRuntime configuration ready.initial.created ready.initial.credential target prepared)
      index.val target bounds previous ready adversary).IsTotalQueryBound
      (qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps) := by
  exact RegistrationNativePlatformPublicAdapterLiveFsHandleWork.handle_total configuration caps allocation
    qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound
    bounds previous qRead adversary respects index target ready prepared

/-- The interpreted final material probe retains the same public work cap in every World and stop. -/
theorem probe_queries (world : CellService.World) (stop : Direction → Nat) :
    (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      (CellService.targetProbe (tposAt setup.source.crypto budget target index)
        (handleClient (sourceRuntime configuration ready.initial.created ready.initial.credential target prepared)
          index.val target bounds previous ready adversary))).IsTotalQueryBound
      (qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps) := by
  apply CellService.targetProbe_queries
  exact (handle_total configuration target index ready prepared bounds previous adversary qRead respects caps allocation
    qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound).simulateQ_of_step
    (RegistrationNativePlatformPublicAdapterLiveFsStartHop.world_query_bound setup.source world stop)

/-- The original positive-stop core bridge also keeps the same public work cap, with its probe still free. -/
theorem probe_core_queries (stop : Direction → Nat) (positive : ∃ direction, stop direction ≠ 0) :
    ∀ world,
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.impl setup.source world stop + CellService.coins)
      (simulateQ CellService.toCore
        (CellService.targetProbe (tposAt setup.source.crypto budget target index)
          (handleClient (sourceRuntime configuration ready.initial.created ready.initial.credential target prepared)
            index.val target bounds previous ready adversary)))).IsTotalQueryBound
      (qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps) := by
  apply CellService.targetProbe_core_queries setup.source stop positive
  intro world
  exact (handle_total configuration target index ready prepared bounds previous adversary qRead respects caps allocation
    qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound).simulateQ_of_step
    (RegistrationNativePlatformPublicAdapterLiveFsStartHop.world_query_bound setup.source world stop)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.cands_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.cands_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.cands_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.cands_bound]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.handle_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.handle_total

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.handle_total includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.handle_total]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.probe_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.probe_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.probe_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.handle_total]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.probe_core_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.probe_core_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.probe_core_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_core_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.handle_total]
