-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSourceClock

/-! The actual physical constructor initializes the challenge-opening invariant. The same frozen Base derives each owner's stored KEM handle and exact generated row in the pool retained by the selected physical Build opening. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceEvents (Event Log Spec)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential



omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The physical prestate of a maintained actual source Base retains precisely that Base's native private pool rows. -/
theorem physical_pool (before : Base) :
    (RegistrationNativePlatformPublicAdapterSourceEvents.store
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before)).backend.1.pool.keys =
      before.1.1.1.1.pool.keys := by
  have same := congrArg (fun current : RegistrationNativePlatformSdkReification.Backend n KemSK × P => current.1.pool.keys)
    before.1.2.base.backend
  exact same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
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
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

/-- Literal source startup and the complete adaptive client derive their own exact challenge-opening invariant. -/
theorem initialized_linked (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bit : Bool) (work : OracleComp Combined Value)
    (result : Value × RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.State
      (n := n) configuration ready.initial.created ready.initial.credential)
    (called : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler configuration ready.initial.created ready.initial.credential bit)
      work).run (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned))) :
    InitialLinked configuration ready.initial.created ready.initial.credential result.2.1.1 result.2.2 := by
  exact clock_program_linked configuration ready.initial.created ready.initial.credential bit work _ (Or.inl ⟨rfl, rfl⟩) result called

/-- A selected actual challenge has its unique literal pre-Build opening, same frozen source objects and full physical pool. -/
theorem initialized_opening (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bit : Bool) (work : OracleComp Combined Value)
    (result : Value × RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.State
      (n := n) configuration ready.initial.created ready.initial.credential)
    (called : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler configuration ready.initial.created ready.initial.credential bit)
      work).run (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (dispatch : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected : result.2.1.1.2.1.selected = some dispatch) :
    ∃ clock frozen payload,
      result.2.2 = some clock ∧ result.2.1.1.2.2 = some frozen ∧ clock.session = dispatch.session ∧
      clock.sourceOrdinal = (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan frozen.2).position ∧
      dispatch.before = RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.sourceObjects
        configuration ready.initial.created ready.initial.credential frozen ∧
      openingAt clock.sourceOrdinal result.2.1.1.1.2 = some ⟨.inl (.inr (.build clock.session (some payload))),
        RegistrationNativePlatformPublicAdapterSourceEvents.store
          (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration ready.initial.created ready.initial.credential frozen)⟩ := by
  rcases initialized_linked configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned
    bit work result called with absent | ⟨actual, clock, frozen, payload, chosen, timed, stored, session, ordinal, sourceObjects, opened⟩
  · rw [selected] at absent
    cases absent.1
  · cases Option.some.inj (chosen.symm.trans selected)
    exact ⟨clock, frozen, payload, timed, stored, session, ordinal, sourceObjects, opened⟩

/-- The actual owner index decodes its derived KEM handle and exact generated private row in the pool of the very selected physical Build opening. -/
theorem initialized_opening_owner_row (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bit : Bool) (work : OracleComp Combined Value)
    (result : Value × RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.State
      (n := n) configuration ready.initial.created ready.initial.credential)
    (called : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler configuration ready.initial.created ready.initial.credential bit)
      work).run (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (dispatch : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected : result.2.1.1.2.1.selected = some dispatch)
    (frozen : RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.Base
      (n := n) configuration ready.initial.created ready.initial.credential)
    (stored : result.2.1.1.2.2 = some frozen) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (found : frozen.1.1.1.1.beacons[index]? = some owner) :
    ∃ clock payload pair,
      result.2.2 = some clock ∧ clock.session = dispatch.session ∧ owner.kemHandle = index ∧
      openingAt clock.sourceOrdinal result.2.1.1.1.2 = some ⟨.inl (.inr (.build clock.session (some payload))),
        RegistrationNativePlatformPublicAdapterSourceEvents.store
          (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration ready.initial.created ready.initial.credential frozen)⟩ ∧
      (RegistrationNativePlatformPublicAdapterSourceEvents.store
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration ready.initial.created ready.initial.credential frozen)).backend.1.pool.keys[index]? = some pair ∧
      pair.1 = owner.kemPublic ∧
      pair ∈ support (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen) := by
  obtain ⟨clock, actualFrozen, payload, timed, frozenAt, session, _ordinal, _objects, opened⟩ :=
    initialized_opening configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bit work result called dispatch selected
  cases Option.some.inj (frozenAt.symm.trans stored)
  obtain ⟨handle, pair, row, publicKey, generated⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.frozen_owner_row configuration objects ensureInit serverEd
      identityIndex identifier rng previous packet ready returned bit work result called frozen stored index owner found
  refine ⟨clock, payload, pair, timed, session, handle, opened, ?_, publicKey, generated⟩
  rw [physical_pool]
  exact row

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.physical_pool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.physical_pool

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_linked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_opening_owner_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_opening_owner_row
