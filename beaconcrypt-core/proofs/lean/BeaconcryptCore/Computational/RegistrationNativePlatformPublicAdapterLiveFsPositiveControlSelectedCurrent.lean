-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlFirstRoot
/-! The original Current replay, reservation, pin and authentication gates lead to the same selected-root retention from their actual reached states. Local source-state fields collect the facts established by the same cold publication and authentication prefix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Local actual-prefix fields for the first selected-root admission. -/
def FirstRootState (hmac : PqxdhSecretInputKdf.HmacSha512) (state : StateH n source P KemSK) : Prop :=
  InvW hmac state ∧ state.1.1.server.consumed = [] ∧ state.1.2.1.2 = none ∧
    state.2 = (∅, 0) ∧ state.1.2.2 = []

/-- The original current-only native mask keeps these same local source fields. -/
theorem firstRootState_mask (hmac : PqxdhSecretInputKdf.HmacSha512) (before : StateH n source P KemSK)
    (prior : FirstRootState hmac before) :
    FirstRootState hmac ((maskNativeH before.1.1, before.1.2), before.2) := by
  rcases prior with ⟨valid, empty, phase, cache, reads⟩
  exact ⟨inv_mask hmac before valid, empty, phase, cache, reads⟩

/-- The actual typed-attempt counter update keeps the same private cache, phase, consumed store and root-reference coherence. -/
theorem firstRootState_tick (hmac : PqxdhSecretInputKdf.HmacSha512)
    (before : List (Option Handle) × StateH n source P KemSK)
    (prior : FirstRootState hmac before.2) : FirstRootState hmac (observedTick before).2 := by
  rcases prior with ⟨valid, empty, phase, cache, reads⟩
  exact ⟨referenceFrame_inv hmac before.2 (observedTick before).2 valid ⟨rfl, rfl, rfl, rfl⟩,
    empty, phase, cache, reads⟩

local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- Actual Current begin retains its original replay view and derives the same selected-root allocation from its actual masked state. -/
theorem control_current_begin_root_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (matching : RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key =
      (controlRuntime initial prepared).publicKey)
    (prior : FirstRootState (controlRuntime initial prepared).setup.hmac before.2) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (some before.2.1.1.server.sessions.length), after) ∈ support
        (currentRun cfg true 0 world stop
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated) before) ∧
      after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding = authenticated.binding ∧
      after.2.1.1.roots ready.reference = .root ∧ after.1 = before.1 ++ [some .root] ∧
      after.2.1.1.server.pin = before.2.1.1.server.pin ∧
      after.2.1.1.server.control = before.2.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  rcases prior with ⟨valid, empty, phase, cache, reads⟩
  obtain ⟨ready, after, member, fields⟩ := control_reference_root_supported initial prepared cfg.reserveRegistration
    world stop before.2.1.1.server.control authenticated (observedMask before) empty matching phase
    (inv_mask cfg.setup.hmac before.2 valid) cache reads
  refine ⟨ready, after, ?_, fields⟩
  rw [current_begin_run_empty cfg true 0 world stop authenticated before empty]
  exact member

/-- Both original replay checks and the actual configured reservation lead to the same selected root from their own reached state. -/
theorem control_after_authentication_root_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (matching : RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key =
      (controlRuntime initial prepared).publicKey)
    (prior : FirstRootState (controlRuntime initial prepared).setup.hmac before.2) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (some before.2.1.1.server.sessions.length), after) ∈ support
        (currentRun cfg true 0 world stop
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated) before) ∧
      after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding = authenticated.binding ∧
      after.2.1.1.roots ready.reference = .root ∧ after.1 = before.1 ++ [some .root] ∧
      after.2.1.1.server.pin = before.2.1.1.server.pin ∧
      after.2.1.1.server.control = before.2.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ready, after, member, fields⟩ := control_current_begin_root_supported initial prepared world stop
    authenticated (observedMask before) matching (firstRootState_mask cfg.setup.hmac before.2 prior)
  refine ⟨ready, after, ?_, fields⟩
  rw [control_after_authentication_run initial prepared true 0 world stop authenticated before prior.2.1]
  exact member

/-- Actual Current authentication requests the public KEM key decoded from the same returned packet. -/
theorem control_current_authentication_pq
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (events : List RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (before after : List (Option Handle) × StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    (.ok (events, .Accepted authenticated), after) ∈ support
      (currentRun cfg true 0 world stop
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary (.authenticate pin packet)) before) →
    RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key = keys.pqKey := by
  dsimp only
  intro supported
  let cfg := controlRuntime initial prepared
  let cells := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
  rw [current_authenticate_run, support_map] at supported
  obtain ⟨actual, member, same⟩ := supported
  have reply := congrArg Prod.fst same
  have actualEq : actual = (.ok (events, .Accepted authenticated), actual.2) := Prod.ext reply rfl
  rw [actualEq] at member
  exact authentication_pq_field cells cfg.setup.source.crypto RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source.verify pin packet identity keys
    identityRead tupleRead events authenticated before.2 actual.2 member

/-- Every actual authentication outcome preserves the same local source-state fields and incoming observations. -/
theorem control_current_authentication_firstRootState
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (result : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) ×
      (List (Option Handle) × StateH n control Unit Unit)) :
    let cfg := controlRuntime initial prepared
    FirstRootState cfg.setup.hmac before.2 →
    result ∈ support (currentRun cfg true 0 world stop
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary (.authenticate pin packet)) before) →
    FirstRootState cfg.setup.hmac result.2.2 ∧ result.2.1 = before.1 := by
  dsimp only
  intro prior supported
  let cfg := controlRuntime initial prepared
  have reference := current_boundary_frame cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected
    cfg.pairs cfg.publicKey cfg.challenge true 0 cfg.reserveRegistration (.authenticate pin packet) before result
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)
  have provider := current_authentication_provider_view cfg true 0 world stop pin packet before result supported
  rw [current_authenticate_run, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  have image := authentication_image cfg.setup.source.crypto
    RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source.verify pin packet before.2 actual
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ member)
  rcases prior with ⟨valid, empty, phase, cache, reads⟩
  exact ⟨⟨referenceFrame_inv cfg.setup.hmac before.2 actual.2 valid reference.2,
    (congrArg (fun value => value.consumed) image).trans empty,
    (congrArg Prod.snd provider).trans phase, reference.2.cache.trans cache,
    reference.2.reads.trans reads⟩, rfl⟩

/-- Actual afterPin authenticates the same decoded matching packet and derives selected-root retention through its unchanged gates. -/
theorem control_after_pin_root_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey)
    (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (matching : keys.pqKey = (controlRuntime initial prepared).publicKey)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (prior : FirstRootState (controlRuntime initial prepared).setup.hmac before.2) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (some before.2.1.1.server.sessions.length), after) ∈ support
        (currentRun cfg true 0 world stop
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet
            (.ok (.Some before.2.1.1.server.pin))) before) ∧
      after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding.server_pin = before.2.1.1.server.pin ∧
      after.2.1.1.roots ready.reference = .root ∧ after.1 = before.1 ++ [some .root] ∧
      after.2.1.1.server.pin = before.2.1.1.server.pin ∧
      after.2.1.1.server.control = before.2.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨events, authenticated, middle, member, pinBound, frame⟩ := control_current_authentication_supported
    initial prepared true 0 world stop before.2.1.1.server.pin packet identity keys identityRead tupleRead before
  have parsed := control_current_authentication_pq initial prepared world stop before.2.1.1.server.pin packet
    identity keys identityRead tupleRead events authenticated before middle member
  have state := control_current_authentication_firstRootState initial prepared world stop before.2.1.1.server.pin packet
    before (.ok (events, .Accepted authenticated), middle) prior member
  have roster := congrArg (fun image => image.sessions) frame
  change middle.2.1.1.server.sessions = before.2.1.1.server.sessions at roster
  have pin := congrArg (fun image => image.pin) frame
  have current := congrArg (fun image => image.control) frame
  obtain ⟨ready, after, tail, appended, bound, rooted, observed, finalPin, finalControl⟩ :=
    control_after_authentication_root_supported initial prepared world stop authenticated middle
      (parsed.trans matching) state.1
  refine ⟨ready, after, ?_, appended.trans (congrArg (fun xs => xs ++ [some ready]) roster),
    (congrArg (fun binding => binding.server_pin) bound).trans pinBound, rooted,
    observed.trans (congrArg (fun entries => entries ++ [some .root]) state.2),
    finalPin.trans pin, finalControl.trans current⟩
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin,
    current_bind_run, mem_support_bind_iff]
  refine ⟨(.ok (events, .Accepted authenticated), middle), member, ?_⟩
  simpa only [roster] using tail

/-- Actual Current Accept uses its original full-pin view before the same selected-root authentication and allocation. -/
theorem control_current_accept_root_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey)
    (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (matching : keys.pqKey = (controlRuntime initial prepared).publicKey)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (prior : FirstRootState (controlRuntime initial prepared).setup.hmac before.2) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (some before.2.1.1.server.sessions.length), after) ∈ support
        (currentRun cfg true 0 world stop
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept packet) before) ∧
      after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding.server_pin = before.2.1.1.server.pin ∧
      after.2.1.1.roots ready.reference = .root ∧ after.1 = before.1 ++ [some .root] ∧
      after.2.1.1.server.pin = before.2.1.1.server.pin ∧
      after.2.1.1.server.control = before.2.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ready, after, member, fields⟩ := control_after_pin_root_supported initial prepared world stop
    packet identity keys identityRead tupleRead matching (observedMask before)
    (firstRootState_mask cfg.setup.hmac before.2 prior)
  refine ⟨ready, after, ?_, fields⟩
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept,
    current_bind_run, current_pin_run, pure_bind]
  exact member

/-- The original typed counter tick precedes the same pin/authentication/selected-root path and retains its exact supported final state. -/
theorem control_current_typed_root_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey)
    (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (matching : keys.pqKey = (controlRuntime initial prepared).publicKey)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (prior : FirstRootState (controlRuntime initial prepared).setup.hmac before.2) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (some before.2.1.1.server.sessions.length), after) ∈ support
        (currentRun cfg true 0 world stop
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) before) ∧
      after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding.server_pin = before.2.1.1.server.pin ∧
      after.2.1.1.roots ready.reference = .root ∧ after.1 = before.1 ++ [some .root] ∧
      after.2.1.1.server.pin = before.2.1.1.server.pin ∧
      after.2.1.1.server.control = before.2.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ready, after, member, fields⟩ := control_current_accept_root_supported initial prepared world stop
    packet identity keys identityRead tupleRead matching (observedTick before)
    (firstRootState_tick cfg.setup.hmac before prior)
  refine ⟨ready, after, ?_, fields⟩
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept,
    current_bind_run, current_tick_run, pure_bind]
  exact member

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.FirstRootState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.FirstRootState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.firstRootState_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.firstRootState_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.firstRootState_tick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.firstRootState_tick

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_begin_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_begin_root_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_authentication_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_authentication_root_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_authentication_pq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_authentication_pq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_authentication_firstRootState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_authentication_firstRootState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_pin_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_pin_root_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_accept_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_accept_root_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_typed_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_typed_root_supported
