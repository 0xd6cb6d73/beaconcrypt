-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkQuery
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopFinite
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopBills

/-! Public work caps for the actual source-runtime handle client. Concrete all-state callbacks supply every weighted-transfer premise internally; the intrinsic least bill is bounded only after deriving the explicit total. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG ledgerG)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (LiveRespects)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error Value : Type}
variable {base : OracleSpec I}

private def liveKind (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain ⊕
    RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) : Option (Fin 14) :=
  match query with
  | .inl publicQuery => some (RegistrationNativeInterface.queryClass
      (RegistrationNativePlatformPublicAdapterInterface.nativeQuery publicQuery))
  | .inr _ => none

private def liveCap (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat) : Option (Fin 14) → Nat
  | none => qRead
  | some kind => budget.cap kind

private def liveCost (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (qGenerate qSign qKeygen qEncap : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Option (Fin 14) → Nat
  | none => readCost
  | some kind => classCost bounds budget qGenerate qSign qKeygen qEncap caps kind

private theorem live_classes (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value)
    (respects : LiveRespects .P budget qRead work) (kind : Option (Fin 14)) :
    work.IsQueryBoundP (fun query => liveKind query = kind) (liveCap budget qRead kind) := by
  cases kind with
  | none =>
    have same : (fun query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P).Domain => liveKind query = none) =
        (fun query => query.isRight = true) := by
      funext query
      cases query <;> simp [liveKind]
    simpa only [same, liveCap] using respects.2
  | some kind =>
    have same : (fun query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P).Domain => liveKind query = some kind) =
        (fun query => RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind kind query = true) := by
      funext query
      cases query <;> simp [liveKind, RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind]
    simpa only [same, liveCap] using respects.1 kind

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
variable {budget : PqxdhDeploymentInterface.Budget}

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


variable (bounds : PqxdhDeploymentInterface.FreshBounds) (previous : P)
variable (qRead : Nat)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
    (source := source) (KemSK := KemSK) .P) Value)

/-- The actual initialized client obeys the public work cap for every same Ready and Prepared. -/
theorem handle_total
    (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (index : Fin (budget.accept + budget.finish))
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) :
    ∀ (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
      (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK),
    (handleClient (cfgAt configuration target ready prepared) index.val target bounds previous ready adversary).IsTotalQueryBound
      (qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps) := by
  intro ready prepared
  have total := weighted_total liveKind
    (liveCost bounds budget qGenerate qSign qKeygen qEncap caps) (liveCap budget qRead)
    (stack (ledgerG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last setup.source.crypto
      ready.initial.public.serverKeyId bounds (some target.2.val))
      (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index.val target))
    (adversary ready.initial.public)
    (fun kind => live_classes budget qRead _ (respects ready.initial.public) kind)
    (fun query before => by
      cases query with
      | inl publicQuery =>
        exact query_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
          registrationBound peerBound bytesBound packetsBound index.val bounds qGenerate (.inl publicQuery) before
      | inr request =>
        exact query_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
          registrationBound peerBound bytesBound packetsBound index.val bounds qGenerate (.inr request) before)
    (initialClientH, cold (RegistrationNativeKemServerState.project ready.initial.state, previous))
  have costSum : (∑ kind : Option (Fin 14),
      liveCost bounds budget qGenerate qSign qKeygen qEncap caps kind * liveCap budget qRead kind) =
      qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps := by
    simp [univ_option, Finset.insertNone, liveCost, liveCap, qWork, Nat.mul_comm, Nat.add_comm]
  rw [costSum] at total
  exact total

/-- The existing intrinsic bill is at most the independently proved public cap, with no loss term. -/
theorem clientBill_le
    (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (index : Fin (budget.accept + budget.finish))
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) :
    ∀ (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
      (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK),
    RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientBill
      (cfgAt configuration target ready prepared) target index bounds previous ready adversary ≤
      qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps := by
  intro ready prepared
  exact RegistrationNativePlatformPublicAdapterLiveFsStartHop.intrinsicBill_le _ _
    (handle_total configuration caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional
      registrationBound peerBound bytesBound packetsBound bounds previous qRead adversary respects index target ready prepared)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.handle_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.handle_total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.handle_total includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.weighted_total,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.query_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.handle_total,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.intrinsicBill_le]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.classCost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.coreCost,
  BeaconcryptCore.Computational.PqxdhDeploymentCompileSecrecy.wrapCost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.qWork includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.classCost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.readCost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.query_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ledger_client_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ledger_read_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.qWork excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.intrinsicBill,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientBill]
