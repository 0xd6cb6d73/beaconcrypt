-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPendingEntry
/-! Actual replay-aware retention and Current admission preserve the same selected token's pending binding. Authentication, pin checks and typed counters use the original packet and complete reached states; local prefix data remain for initialized source discharge. -/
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
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat}

/-- Actual replay-aware reference retention keeps the same selected root, capability and current roster without replacing any reached state. -/
theorem control_reference_pending_root_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (reserve : StateT Unit ProbComp Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (server : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (empty : before.2.1.1.server.consumed = [])
    (matching : RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key =
      (controlRuntime initial prepared).publicKey)
    (fresh : before.2.1.2.1.2 = none)
    (prior : InvW (controlRuntime initial prepared).setup.hmac before.2)
    (emptyCache : before.2.2 = (∅, 0)) (emptyReads : before.2.1.2.2 = []) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (some before.2.1.1.server.sessions.length), after) ∈ support
        (referenceClientRun cfg reserve true 0 world stop server authenticated before) ∧
      after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding = authenticated.binding ∧
      after.2.1.1.roots ready.reference = .root ∧ after.1 = before.1 ++ [some .root] ∧
      after.2.1.1.server.pin = before.2.1.1.server.pin ∧
      after.2.1.1.server.control = before.2.1.1.server.control ∧
      ready.agreement.pending.server_binding = authenticated.binding.server_pin.binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let cells := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
  obtain ⟨ready, middle, member, bound, pending⟩ := control_matching_entry_pending_supported initial prepared 0 world stop
    server authenticated before matching fresh
  obtain ⟨rooted, observed⟩ := entry_first_root cfg true _ server .Fresh authenticated before middle ready
    prior emptyCache emptyReads member
  have frame := server_driver_interpreted_image cfg true 0 cells
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server server .Fresh authenticated) before
    (.ok (.completed RegistrationNativeSecretWord.Word.atom (.server ready)), middle) member
  have consumed := congrArg (fun image => image.consumed) frame
  have roster := congrArg (fun image => image.sessions) frame
  have pin := congrArg (fun image => image.pin) frame
  have current := congrArg (fun image => image.control) frame
  obtain ⟨after, retained, sessions, retainedPin, retainedControl⟩ := retain_empty_supported ready middle.2
    (consumed.trans empty) world stop cfg.setup.source
  have roots := retain_root_fields cells ready middle.2
    (.ok (some middle.2.1.1.server.sessions.length), after) retained
  refine ⟨ready, (middle.1, after), ?_, sessions.trans (congrArg (fun xs => xs ++ [some ready]) roster),
    bound, (congrArg (fun values => values ready.reference) roots.1).trans rooted, observed,
    retainedPin.trans pin, retainedControl.trans current, pending⟩
  rw [reference_client_run, mem_support_bind_iff]
  refine ⟨(.ok (.completed RegistrationNativeSecretWord.Word.atom (.server ready)), middle), member, ?_⟩
  rw [reference_finish_run, support_map]
  refine ⟨(.ok (some middle.2.1.1.server.sessions.length), after), retained, ?_⟩
  exact Prod.ext (congrArg (fun length => RustM.ok (some length)) (congrArg List.length roster)) rfl

/-- Actual Current begin retains its original replay view and derives the same selected-root allocation from its actual masked state. -/
theorem control_current_begin_pending_root_supported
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
      after.2.1.1.server.control = before.2.1.1.server.control ∧
      ready.agreement.pending.server_binding = authenticated.binding.server_pin.binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  rcases prior with ⟨valid, empty, phase, cache, reads⟩
  obtain ⟨ready, after, member, fields⟩ := control_reference_pending_root_supported initial prepared cfg.reserveRegistration
    world stop before.2.1.1.server.control authenticated (observedMask before) empty matching phase
    (inv_mask cfg.setup.hmac before.2 valid) cache reads
  refine ⟨ready, after, ?_, fields⟩
  rw [current_begin_run_empty cfg true 0 world stop authenticated before empty]
  exact member


/-- Both original replay checks and the actual configured reservation lead to the same selected root from their own reached state. -/
theorem control_after_authentication_pending_root_supported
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
      after.2.1.1.server.control = before.2.1.1.server.control ∧
      ready.agreement.pending.server_binding = authenticated.binding.server_pin.binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ready, after, member, fields⟩ := control_current_begin_pending_root_supported initial prepared world stop
    authenticated (observedMask before) matching (firstRootState_mask cfg.setup.hmac before.2 prior)
  refine ⟨ready, after, ?_, fields⟩
  rw [control_after_authentication_run initial prepared true 0 world stop authenticated before prior.2.1]
  exact member


/-- Actual afterPin authenticates the same decoded matching packet and derives selected-root retention through its unchanged gates. -/
theorem control_after_pin_pending_root_supported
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
      after.2.1.1.server.control = before.2.1.1.server.control ∧
      ready.agreement.pending.server_binding = before.2.1.1.server.pin.binding := by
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
  obtain ⟨ready, after, tail, appended, bound, rooted, observed, finalPin, finalControl, pending⟩ :=
    control_after_authentication_pending_root_supported initial prepared world stop authenticated middle
      (parsed.trans matching) state.1
  refine ⟨ready, after, ?_, appended.trans (congrArg (fun xs => xs ++ [some ready]) roster),
    (congrArg (fun binding => binding.server_pin) bound).trans pinBound, rooted,
    observed.trans (congrArg (fun entries => entries ++ [some .root]) state.2),
    finalPin.trans pin, finalControl.trans current,
    pending.trans (congrArg (fun actual => actual.binding) pinBound)⟩
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin,
    current_bind_run, mem_support_bind_iff]
  refine ⟨(.ok (events, .Accepted authenticated), middle), member, ?_⟩
  simpa only [roster] using tail


/-- Actual Current Accept uses its original full-pin view before the same selected-root authentication and allocation. -/
theorem control_current_accept_pending_root_supported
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
      after.2.1.1.server.control = before.2.1.1.server.control ∧
      ready.agreement.pending.server_binding = before.2.1.1.server.pin.binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ready, after, member, fields⟩ := control_after_pin_pending_root_supported initial prepared world stop
    packet identity keys identityRead tupleRead matching (observedMask before)
    (firstRootState_mask cfg.setup.hmac before.2 prior)
  refine ⟨ready, after, ?_, fields⟩
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept,
    current_bind_run, current_pin_run, pure_bind]
  exact member


/-- The original typed counter tick precedes the same pin/authentication/selected-root path and retains its exact supported final state. -/
theorem control_current_typed_pending_root_supported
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
      after.2.1.1.server.control = before.2.1.1.server.control ∧
      ready.agreement.pending.server_binding = before.2.1.1.server.pin.binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ready, after, member, fields⟩ := control_current_accept_pending_root_supported initial prepared world stop
    packet identity keys identityRead tupleRead matching (observedTick before)
    (firstRootState_tick cfg.setup.hmac before prior)
  refine ⟨ready, after, ?_, fields⟩
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept,
    current_bind_run, current_tick_run, pure_bind]
  exact member

/-- The actual public H Accept reply carries its exact selected-root observation and retained capability at the full reached state. -/
theorem control_accept_h_pending_root_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey)
    (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (matching : keys.pqKey = (controlRuntime initial prepared).publicKey)
    (before : StateH n control Unit Unit)
    (prior : FirstRootState (controlRuntime initial prepared).setup.hmac before) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, ((.ok (some before.1.1.server.sessions.length), [some .root]), after) ∈ support
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
          RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
          ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
            cfg.challenge true cfg.reserveRegistration 0 packet).run before)) ∧
      after.1.1.server.sessions = before.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding.server_pin = before.1.1.server.pin ∧
      after.1.1.roots ready.reference = .root ∧ after.1.1.server.pin = before.1.1.server.pin ∧
      after.1.1.server.control = before.1.1.server.control ∧
      ready.agreement.pending.server_binding = before.1.1.server.pin.binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ready, after, member, sessions, binding, rooted, observed, pin, current, pending⟩ :=
    control_current_typed_pending_root_supported initial prepared world stop packet identity keys identityRead tupleRead
      matching ([], before) prior
  refine ⟨ready, after.2, ?_, sessions, binding, rooted, pin, current, pending⟩
  rw [accept_h_current_run, support_map]
  refine ⟨(.ok (some before.1.1.server.sessions.length), after), member, ?_⟩
  exact Prod.ext (Prod.ext rfl observed) rfl


/-- The literal raw adapter computes exposure from its actual pre-tick ordinal and retains the same selected-root token, observation and full poststate. -/
theorem control_accept_raw_pending_root_supported
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (raw : Slice U8) (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = some packet)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (matching : keys.pqKey = (controlRuntime initial prepared).publicKey)
    (before : StateH n control Unit Unit)
    (prior : FirstRootState (controlRuntime initial prepared).setup.hmac before)
    (ordinal : before.1.1.parsedAccepts = 0) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, ((some before.1.1.server.sessions.length, [some .root]), after) ∈ support
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
          RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
          ((lowH cfg 0 before.1.1.parsedAccepts (.inl (.inr (.accept raw)))).run before)) ∧
      after.1.1.server.sessions = before.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding.server_pin = before.1.1.server.pin ∧
      after.1.1.roots ready.reference = .root ∧ after.1.1.server.pin = before.1.1.server.pin ∧
      after.1.1.server.control = before.1.1.server.control ∧
      ready.agreement.pending.server_binding = before.1.1.server.pin.binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let cells := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
  obtain ⟨ready, after, member, fields⟩ := control_accept_h_pending_root_supported initial prepared world stop
    packet identity keys identityRead tupleRead matching before prior
  have exposed : decide (before.1.1.parsedAccepts = cfg.selectedAccept) = true := by
    change decide (before.1.1.parsedAccepts = 0) = true
    rw [ordinal]
    rfl
  refine ⟨ready, after, ?_, fields⟩
  exact raw_accept_supported cfg 0 before.1.1.parsedAccepts cells raw packet decoded
    before.1.1.server.sessions.length [some .root] before after (by rw [exposed]; exact member)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_reference_pending_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_reference_pending_root_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_begin_pending_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_begin_pending_root_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_authentication_pending_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_authentication_pending_root_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_pin_pending_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_after_pin_pending_root_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_accept_pending_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_accept_pending_root_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_typed_pending_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_typed_pending_root_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_accept_h_pending_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_accept_h_pending_root_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_accept_raw_pending_root_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_accept_raw_pending_root_supported
