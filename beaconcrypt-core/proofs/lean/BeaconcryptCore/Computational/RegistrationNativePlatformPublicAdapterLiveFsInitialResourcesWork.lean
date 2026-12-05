-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWorkQuery
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHopWork
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopFinite

/-! Public work cap of the actual initial client at the source runtime. Under the original public caps and read cap of every publication, the per-query prices of the stacked initial client add up to the explicit public cap `initialQWork`, so the actual initialized initial client from the same Ready and cold Word state makes at most `initialQWork` cell-or-coin queries. Only after this independent total bound is proved is the intrinsic least bill of the same client compared with it. The same cap bounds the interpreted client in every World and stop schedule, and the INIT-forwarded initial work with its final target-key probe in every World: this is the work bound that the INIT reduction and start-hop resource theorems take. No loss is involved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWork (cfgAt coreCost readCost weighted_total)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (wordH initializedRuntime cold)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (initialG initialClient initialClientGI tposI)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds (initialCap)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHop (initialCoreWork)
open RegistrationNativePlatformPublicAdapterLiveFsInitialEvents (LiveRespects)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopAt)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error Value : Type}
variable {base : OracleSpec I}

/-- The weighted class sum of the per-query prices and counts is exactly the public cap. -/
theorem initial_cost_sum (budget : PqxdhDeploymentInterface.Budget) (qRead qSign qKeygen qEncap : Nat)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps) :
    (∑ kind : Option (Fin 12), initialCost qSign qKeygen qEncap caps kind * initialQueryCap budget qRead kind) =
      initialQWork budget qRead qSign qKeygen qEncap caps := by
  rw [Fintype.sum_option]
  simp only [initialCost, initialQueryCap, initialQWork]
  rw [Nat.add_comm, Nat.mul_comm readCost qRead]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_cost_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_cost_sum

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
variable (qSign qKeygen qEncap : Nat)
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

variable (previous : P) (qRead : Nat)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)

/-- The actual initialized initial client obeys the public work cap for every Ready and Prepared, every root index, target and bit. -/
theorem initial_total
    (bounded : ∀ publication, LiveRespects budget qRead (adversary publication))
    (index : Fin (budget.accept + budget.finish))
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool) :
    ∀ (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
      (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK),
    (initialClient (cfgAt configuration target ready prepared) index.val target bit previous ready adversary).IsTotalQueryBound
      (initialQWork budget qRead qSign qKeygen qEncap caps) := by
  intro ready prepared
  have total := weighted_total (initialQueryKind (source := source) (KemSK := KemSK))
    (initialCost qSign qKeygen qEncap caps) (initialQueryCap budget qRead)
    (stack (initialG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last (some target.2.val) bit)
      (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index.val target))
    (adversary ready.initial.public)
    (fun kind => initial_query_classes budget qRead _ (bounded ready.initial.public) kind)
    (fun query before => initial_query_cost configuration target ready prepared caps allocation qSign qKeygen qEncap
      signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound index.val bit query before)
    (initialClientGI, cold (RegistrationNativeKemServerState.project ready.initial.state, previous))
  rw [initial_cost_sum] at total
  exact total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_total

/-- The intrinsic least bill of the actual initial client is at most the independently proved public cap. -/
theorem initial_bill_le
    (bounded : ∀ publication, LiveRespects budget qRead (adversary publication))
    (index : Fin (budget.accept + budget.finish))
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool) :
    ∀ (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
      (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK),
    RegistrationNativePlatformPublicAdapterLiveFsStartHop.intrinsicBill
      (initialClient (cfgAt configuration target ready prepared) index.val target bit previous ready adversary) ≤
      initialQWork budget qRead qSign qKeygen qEncap caps := by
  intro ready prepared
  exact RegistrationNativePlatformPublicAdapterLiveFsStartHop.intrinsicBill_le _ _
    (initial_total configuration caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
      registrationBound peerBound bytesBound packetsBound previous qRead adversary bounded index target bit ready prepared)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_bill_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_bill_le

/-- In every World and stop schedule, the interpreted actual initial client keeps the public cap: each cell or coin query costs at most one coin. -/
theorem initial_world_bound
    (bounded : ∀ publication, LiveRespects budget qRead (adversary publication))
    (index : Fin (budget.accept + budget.finish))
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool) :
    ∀ (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
      (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
      (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat),
    (simulateQ (CellService.impl (cfgAt configuration target ready prepared).setup.source world stop + CellService.coins)
      (initialClient (cfgAt configuration target ready prepared) index.val target bit previous ready adversary)).IsTotalQueryBound
        (initialQWork budget qRead qSign qKeygen qEncap caps) := by
  intro ready prepared world stop
  exact (initial_total configuration caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
    registrationBound peerBound bytesBound packetsBound previous qRead adversary bounded index target bit ready
    prepared).simulateQ_of_step
      (RegistrationNativePlatformPublicAdapterLiveFsStartHop.world_query_bound
        (cfgAt configuration target ready prepared).setup.source world stop)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_world_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_world_bound

/-- The INIT-forwarded actual initial work, with its final target-key probe, keeps the public cap in every World at the protected stop schedule: the `workBound` form of the INIT reduction resource theorem. -/
theorem initial_core_work_bound
    (bounded : ∀ publication, LiveRespects budget qRead (adversary publication))
    (index : Fin (budget.accept + budget.finish))
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool) :
    ∀ (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
      (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) world,
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.impl
        (cfgAt configuration target ready prepared).setup.source world (stopAt target index) + CellService.coins)
      (initialCoreWork (cfgAt configuration target ready prepared) target bit index previous ready adversary)).IsTotalQueryBound
        (initialQWork budget qRead qSign qKeygen qEncap caps) := by
  intro ready prepared
  exact CellService.targetProbe_core_queries (cfgAt configuration target ready prepared).setup.source (stopAt target index)
    ⟨.serverToBeacon, Nat.one_ne_zero⟩ CellService.coins tposI
    (initialClient (cfgAt configuration target ready prepared) index.val target bit previous ready adversary)
    (initialQWork budget qRead qSign qKeygen qEncap caps)
    (fun world => initial_world_bound configuration caps allocation qSign qKeygen qEncap signing keygenBound encapBound
      functional registrationBound peerBound bytesBound packetsBound previous qRead adversary bounded index target bit
      ready prepared world (stopAt target index))

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_core_work_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_core_work_bound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork
