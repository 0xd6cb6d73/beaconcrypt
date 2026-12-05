-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsFreshness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsBoundary
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed
/-! Actual token move and terminal Beacon handshake erasure combine with the global challenged-Beacon sequence-one exclusion. Original pre-Build J survives every actual Build result, including failure and divergence. Earlier disclosures and byte aliases remain freshness obligations; application plaintext has no live-read address. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P Value : Type} {source : RegistrationNativeMldsa.Source}
/-- Moving the linked Server token and reaching Established or Aborted removes the direct protected handshake addresses. This boundary does not forget earlier disclosures or prohibit later ratchet descendants. -/
theorem completion_boundary (budget : PqxdhDeploymentInterface.Budget) (w : Witness budget)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R P)
    (beacon : beaconcrypt_public_wrapper.beacon.Beacon)
    (found : (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before).beacons w.owner = some beacon)
    (closed : Closed beacon.state) :
    let objects := RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterStore.move before w.token)
    RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views (.tokenRoot w.token) objects = none ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views (.tokenInput w.token) objects = none ∧
      ∀ field, RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views (.beacon w.owner field) objects = none :=
  completion_boundary_fields view views before w.token w.owner beacon found closed
/-- An admitted actual Build retains the original frozen J bit on success, failure and divergence; its public reply log never replaces that pre-Build receipt. -/
theorem challenge_J_preserved {Reader Response : Type}
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (implementation : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
      (RegistrationNativePlatformPublicAdapterSourceRuntime.M n KemSK R P))
    (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
      (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Platform R P))
    (allowed : !before.backend.2.2.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
    (after : RustM (Option PqxdhServerRegistrationPublication.Response × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) ×
      (RegistrationNativePlatformSdkReification.Backend n KemSK ×
        RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Platform R P))
    (supported : after ∈ support (RegistrationNativePlatformPublicAdapterSourceRuntime.run
      (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge implementation bit session left right) before)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible crypto codec after.2.2.2 =
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible crypto codec
        (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.dispatch session left right bit
          (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) before.backend.2.2) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_admitted implementation bit session left right before allowed,
    support_map] at supported
  obtain ⟨result, _, rfl⟩ := supported
  rcases result with ⟨outcome, reached⟩
  cases outcome <;> rfl
section Configured
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {I E Error : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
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
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
include objects ensureInit serverEd in
/-- Every supported initialized actual challenge/read run has no retained sequence-one receiver key at its witnessed Beacon, after arbitrary later adaptive callbacks. There is no claim about Server receivers. Application plaintext has no read address, and prior protected replies or byte aliases still break InitialFresh. -/
theorem no_seq1_skipped (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (previous : P) (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : Ready) (returned : packet.val.1.ready = some ready) (bit : Bool) (work : OracleComp Combined Value)
    (output : Output n source KemSK R P Value)
    (supported : output ∈ support (RegistrationNativePlatformPublicAdapterSourceRuntime.run
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.interpreter configuration ready.initial.created bit) work)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initial packet.val.2 ready previous)))
    (w : Witness budget) (selected : witness setup.source wire budget output = some w)
    (value : Value) (current : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (actual : output.1 = .ok (value, current)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.read configuration.view configuration.views
      (.skipped (.beacon w.owner) 1#u64) current = none :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.initialized_receiver_safe
    configuration objects ensureInit serverEd identityIndex identifier rng wire budget previous packet ready returned
    bit work output supported w selected value current actual
end Configured
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.completion_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.completion_boundary
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.challenge_J_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.challenge_J_preserved
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.no_seq1_skipped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.no_seq1_skipped
