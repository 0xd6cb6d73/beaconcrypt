-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandlesPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomRoster
/-! The actual supported physical constructor establishes the source owner/handle invariant directly from its empty roster and pool. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
section Source
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable {Value : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)

local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared
local notation "WorldM" => StateT (PqxdhRecordLiftWorld.State n) ProbComp

include objects serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The supported physical constructor starts with no Beacon owner. -/
private theorem initial_empty (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready) :
    ready.initial.state.beacons = [] ∧ ready.initial.state.pool.keys = [] := by
  let : AdapterBeaconConstructorRequestMonad.Operations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)
  let : CryptoOperations (RustT WorldM) := RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)
  let : ChildOperations (RustT WorldM) := RegistrationNativePlatformPublicAdapterInitialization.children (n := n)
  let : LocalOperations (RustT WorldM) := RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  have supported := (RegistrationNativePlatformPublicAdapterInitializationPhysical.receipt
    setup configuration.generator configuration.view previous identityIndex identifier rng packet).property
  let signing := RegistrationNativePlatformPublicAdapterInitialization.signing (n := n) setup configuration.generator configuration.view
    ensureInit serverEd
  let mldsa := RegistrationNativePlatformPublicAdapterInitialization.mldsa (n := n) configuration.generator configuration.view
    configuration.mlGeneration
  obtain ⟨prepared, nextRng, before, after, _keys, finished⟩ :=
    AdapterServerConstructorRunnerSource.selected setup configuration.generator configuration.view configuration.views objects ensureInit
      signing mldsa identityIndex identifier rng packet.val.1 ready supported returned
  simp only [AdapterServerConstructorInitialized.finish, StateT.run, mem_support_bind_iff] at finished
  obtain ⟨installed, _installed, pinned, _pinned, finished⟩ := finished
  split at finished
  · simp only [mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at finished
    obtain ⟨equal, _after⟩ := finished
    subst ready
    exact ⟨rfl, rfl⟩
  · simp only [mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and] at finished

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Owner/handle alignment is derived from this actual supported physical startup. -/
theorem startup_handles (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.Aligned setup ready.initial.state := by
  obtain ⟨owners, keys⟩ := initial_empty configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned
  exact empty_native_handles ready.initial.state owners keys

include objects ensureInit serverEd in
/-- The complete initialized combined client derives current and frozen owner/handle alignment internally. -/
theorem initialized_handles (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
    (result : Value × RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.State
      (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler configuration ready.initial.created ready.initial.credential bit)
      work).run (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    InitialAligned configuration ready.initial.created ready.initial.credential result.2.1.1 := by
  apply clock_program_handles configuration ready.initial.created ready.initial.credential bit work _ result _ supported
  refine ⟨?_, ?_⟩
  · exact startup_handles configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned
  · intro frozen found
    cases found

end Source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.startup_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.startup_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.initialized_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.initialized_handles
