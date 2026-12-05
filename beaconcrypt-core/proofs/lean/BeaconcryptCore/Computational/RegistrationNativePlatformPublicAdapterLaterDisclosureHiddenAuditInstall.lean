-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownGhost

/-! Actual hidden-install slot updates for the record view used by archival later disclosure. Both handle kinds are treated on every supported protocol result: success records the supplied slot at the actual target, while refusal preserves the entire slot map. Admission and list bounds are derived inside the proofs, not supplied as final caller slot/source certificates. These are local transition laws; the whole-run ghost relation, audit and until-bad bound remain separate obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface
open PqxdhRecordLiftProtocol (Control installServer installBeacon resolve markUsed BeaconReady)
open PqxdhRecordLiftIdeal (handleSlot peerSlot ownerSlot)
open PqxdhRecordLiftWorldCompiler (StoredKernel Phase)
open Classical
variable {n : Nat}

theorem install_beacon_slots (owner : Nat) (shell : BeaconShell) (slot : Slot n)
    (before : Control n) (result : Bool × Control n)
    (reached : result ∈ support ((installBeacon owner shell (.hidden slot)).run before)) :
    ∀ handle, handleSlot result.2 handle =
      if result.1 then (if handle = .owner owner then some slot else handleSlot before handle)
      else handleSlot before handle := by
  simp only [installBeacon, StateT.run] at reached
  split at reached
  · rename_i admitted
    have ready : before.owners[owner]? = some (.inactive .initSent) := admitted.1
    obtain ⟨ownerBound, _⟩ := List.getElem?_eq_some_iff.mp ready
    simp only [resolve, bind_pure_comp, Functor.map_map, support_map] at reached
    obtain ⟨_, _, found⟩ := reached
    cases found
    intro handle
    cases handle with
    | peer keyId =>
      simp [handleSlot, peerSlot, markUsed]
    | owner other =>
      by_cases same : other = owner
      · subst other
        simp [handleSlot, ownerSlot, Phase.origin, StoredKernel.origin, ownerBound]
      · simp [handleSlot, ownerSlot, same, Ne.symm same]
  · simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    intro handle
    simp

theorem install_server_slots (keyId : Std.U64) (binding : PeerBinding) (slot : Slot n)
    (before : Control n) (result : Bool × Control n)
    (reached : result ∈ support ((installServer keyId binding (.hidden slot)).run before)) :
    ∀ handle, handleSlot result.2 handle =
      if result.1 then (if handle = .peer keyId then some slot else handleSlot before handle)
      else handleSlot before handle := by
  cases serverFound : before.server with
  | none =>
    simp only [installServer, StateT.run, serverFound, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    intro handle
    simp
  | some server =>
    simp only [installServer, StateT.run, serverFound] at reached
    split at reached
    · simp only [resolve, bind_pure_comp, Functor.map_map, support_map] at reached
      obtain ⟨_, _, found⟩ := reached
      cases found
      intro handle
      cases handle with
      | peer other =>
        by_cases same : other = keyId
        · subst other
          simp [handleSlot, peerSlot, StoredKernel.origin]
        · simp [handleSlot, peerSlot, StoredKernel.origin, serverFound, same]
      | owner other =>
        simp [handleSlot, ownerSlot, markUsed]
    · simp only [support_pure, Set.mem_singleton_iff] at reached
      cases reached
      intro handle
      simp

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.install_beacon_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.install_beacon_slots

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.install_beacon_slots includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.installBeacon]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.install_server_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.install_server_slots

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.install_server_slots includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.installServer]

/-! Actual protocol installations preserve every already-hidden handle, for both known and hidden kernel references. Success can install a known reference only into a vacant peer or an inactive ready owner, so it cannot clear an existing hidden slot. Refusal preserves the whole control. All vacancy/readiness and bounds are derived from supported operation branches; callers provide no admission certificate. This is a local component of the eligible-test relation, not the until-bad coupling or audit bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface
open PqxdhRecordLiftProtocol (Control installServer installBeacon resolve markUsed BeaconReady)
open PqxdhRecordLiftIdeal (handleSlot peerSlot ownerSlot)
open PqxdhRecordLiftWorldCompiler (StoredKernel Phase)
open Classical
variable {n : Nat}

theorem install_beacon_preserves_hidden (owner : Nat) (shell : BeaconShell) (reference : KernelRef n)
    (before : Control n) (result : Bool × Control n)
    (reached : result ∈ support ((installBeacon owner shell reference).run before)) :
    ∀ handle, (handleSlot before handle).isSome → (handleSlot result.2 handle).isSome := by
  cases reference with
  | hidden slot =>
    intro handle prior
    rw [install_beacon_slots owner shell slot before result reached handle]
    split
    · split
      · rfl
      · exact prior
    · exact prior
  | known kernel =>
    simp only [installBeacon, StateT.run] at reached
    split at reached
    · rename_i admitted
      have ready : before.owners[owner]? = some (.inactive .initSent) := admitted.1
      obtain ⟨ownerBound, _⟩ := List.getElem?_eq_some_iff.mp ready
      simp only [resolve, pure_bind, support_pure, Set.mem_singleton_iff] at reached
      cases reached
      intro handle prior
      cases handle with
      | peer keyId => simpa [handleSlot, peerSlot, markUsed] using prior
      | owner other =>
        by_cases same : other = owner
        · subst other
          simp [handleSlot, ownerSlot, ready, Phase.origin] at prior
        · simpa [handleSlot, ownerSlot, same, Ne.symm same] using prior
    · simp only [support_pure, Set.mem_singleton_iff] at reached
      cases reached
      exact fun _ prior => prior

theorem install_server_preserves_hidden (keyId : Std.U64) (binding : PeerBinding) (reference : KernelRef n)
    (before : Control n) (result : Bool × Control n)
    (reached : result ∈ support ((installServer keyId binding reference).run before)) :
    ∀ handle, (handleSlot before handle).isSome → (handleSlot result.2 handle).isSome := by
  cases reference with
  | hidden slot =>
    intro handle prior
    rw [install_server_slots keyId binding slot before result reached handle]
    split
    · split
      · rfl
      · exact prior
    · exact prior
  | known kernel =>
    cases serverFound : before.server with
    | none =>
      simp only [installServer, StateT.run, serverFound, support_pure, Set.mem_singleton_iff] at reached
      cases reached
      exact fun _ prior => prior
    | some server =>
      simp only [installServer, StateT.run, serverFound] at reached
      split at reached
      · rename_i admitted
        have empty : server.peers keyId = none := admitted.1
        simp only [resolve, pure_bind, support_pure, Set.mem_singleton_iff] at reached
        cases reached
        intro handle prior
        cases handle with
        | peer other =>
          by_cases same : other = keyId
          · subst other
            simp [handleSlot, peerSlot, serverFound, empty] at prior
          · simpa [handleSlot, peerSlot, serverFound, same] using prior
        | owner other => simpa [handleSlot, ownerSlot, markUsed] using prior
      · simp only [support_pure, Set.mem_singleton_iff] at reached
        cases reached
        exact fun _ prior => prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.install_beacon_preserves_hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.install_beacon_preserves_hidden

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.install_beacon_preserves_hidden includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.installBeacon]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.install_server_preserves_hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.install_server_preserves_hidden

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.install_server_preserves_hidden includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.installServer]

/-! A successful original hidden Server insertion installs the same slot at the key id in its actual published reply. The original request/into-parts/finish carriers determine that id, and PublicationFinish returns success only after the actual Protocol installation returns true. Refusal and every Rust failure/Err outcome are retained. The successful reply is a local operational case, to be derived internally for eligible runs; no final caller success, admission, frame, source or slot certificate is added. This does not yet prove the eligible-test coupling, unused-seed audit or its bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftProtocol (Control effects installServer ServiceSpec)
open PqxdhRecordLiftInterface (Slot EnvEffects PeerBinding effectKind)
open PqxdhRecordLiftIdeal (handleSlot)
open Classical
variable {n : Nat} {Encoded : Type}

theorem hidden_server_install_slot (control : pqxdh.ServerState) (slot : Slot n)
    (published : registration.PublishedServerResponse Encoded) (before : Control n)
    (result : RustM (RegistrationHiddenInstall.Result Encoded) × Control n)
    (reached : result ∈ support ((simulateQ effects (RegistrationHiddenInstall.install control slot published)).run before))
    (reply : peer.PublishedPeer Encoded) (successful : result.1 = .ok (.Ok reply)) :
    handleSlot result.2 (.peer reply.key_id) = some slot := by
  unfold RegistrationHiddenInstall.install at reached
  generalize preparedFound : peer.begin_peer_insert control published = prepared at reached
  cases prepared with
  | fail error =>
    change result ∈ support (pure (.fail error, before) : OracleComp (ServiceSpec n) _) at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    cases successful
  | div =>
    change result ∈ support (pure (.div, before) : OracleComp (ServiceSpec n) _) at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    cases successful
  | ok prepared =>
    cases prepared with
    | Err previous =>
      change result ∈ support (pure (.ok (.Err previous), before) : OracleComp (ServiceSpec n) _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      cases reached
      cases successful
    | Ok pending =>
      change result ∈ support (do
        let installed : Bool × Control n ← (effects (.inr (.installServer pending.peer.binding.assigned_key_id
          (PeerBinding.ofSession pending.peer.binding) (.hidden slot)))).run before
        pure ((if installed.1 then .ok (.Ok ⟨pending.next,
          pending.peer.binding.assigned_key_id, pending.encoded⟩)
          else .ok (.Err pending.previous)), installed.2)) at reached
      obtain ⟨installed, installedReached, found⟩ := OracleComp.mem_support_bind_peel _ _ reached
      simp only [support_pure, Set.mem_singleton_iff] at found
      cases found
      change installed ∈ support (do
        let _ ← OracleComp.lift ((ServiceSpec n).query (.charge (effectKind (.inr
          (.installServer pending.peer.binding.assigned_key_id (PeerBinding.ofSession pending.peer.binding) (.hidden slot))))))
        (installServer pending.peer.binding.assigned_key_id (PeerBinding.ofSession pending.peer.binding)
          (.hidden slot)).run before) at installedReached
      obtain ⟨_, _, installReached⟩ := OracleComp.mem_support_bind_peel _ _ installedReached
      cases inserted : installed.1 with
      | false =>
        simp only [inserted, Bool.false_eq_true, reduceIte] at successful
        cases successful
      | true =>
        simp only [inserted, reduceIte] at successful
        cases successful
        simpa [inserted] using install_server_slots pending.peer.binding.assigned_key_id
          (PeerBinding.ofSession pending.peer.binding) slot before installed installReached
          (.peer pending.peer.binding.assigned_key_id)

theorem hidden_server_after_slot (control : pqxdh.ServerState) (slot : Slot n)
    (publication : RustM (RegistrationWorldServerPublication.Result Encoded)) (before : Control n)
    (result : RustM (RegistrationHiddenInstall.Result Encoded) × Control n)
    (reached : result ∈ support ((simulateQ effects (RegistrationHiddenInstall.after control slot publication)).run before))
    (reply : peer.PublishedPeer Encoded) (successful : result.1 = .ok (.Ok reply)) :
    handleSlot result.2 (.peer reply.key_id) = some slot := by
  cases publication with
  | fail error =>
    change result ∈ support (pure (.fail error, before) : OracleComp (ServiceSpec n) _) at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    cases successful
  | div =>
    change result ∈ support (pure (.div, before) : OracleComp (ServiceSpec n) _) at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    cases successful
  | ok publication =>
    cases publication with
    | Err previous =>
      change result ∈ support (pure (.ok (.Err previous), before) : OracleComp (ServiceSpec n) _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      cases reached
      cases successful
    | Ok publication =>
      exact hidden_server_install_slot control slot publication before result reached reply successful

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_install_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_install_slot

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_install_slot includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.installServer]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_after_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_after_slot

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_after_slot includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.installServer]

/-! This component follows the original Beacon install through the actual World-only frontend and hidden-reference rerouting. The local scope fact is derived from the actual install program; it is not a caller premise. Every successful response installs the same actual Protocol hidden owner slot. Eligible composition, the OnTests coupling, unused-seed audit and its bound remain open. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftProtocol (Control effects installBeacon ServiceSpec)
open PqxdhRecordLiftInterface (Slot EnvEffects BeaconShell effectKind)
open PqxdhRecordLiftIdeal (handleSlot)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (Quiet OnlyWorld restrict)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail)
open Classical
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

private theorem state_bind_apply {σ α β : Type} {m : Type → Type} [Monad m]
    (work : StateT σ m α) (next : α → StateT σ m β) (state : σ) :
    (work >>= next) state = (do let result ← work state; next result.1 result.2) := rfl

private theorem state_lift_apply {σ α : Type} {m : Type → Type} [Monad m]
    (work : m α) (state : σ) :
    (StateT.lift work : StateT σ m α) state = (do let result ← work; pure (result, state)) := rfl

private theorem state_pure_apply {σ α : Type} {m : Type → Type} [Monad m]
    (value : α) (state : σ) : (pure value : StateT σ m α) state = pure (value, state) := rfl

private theorem state_map_apply {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → β) (work : StateT σ m α) (state : σ) :
    (f <$> work) state = (fun result => (f result.1, result.2)) <$> work state :=
  StateT.run_map f work state

private theorem state_modify_apply {σ : Type} {m : Type → Type} [Monad m]
    (f : σ → σ) (state : σ) : (modify f : StateT σ m Unit) state = pure ((), f state) := rfl

private theorem state_seq_apply {σ α β : Type} {m : Type → Type} [Monad m]
    (work : StateT σ m α) (next : StateT σ m β) (state : σ) :
    (work *> next) state = (do let result ← work state; next result.2) := rfl

private noncomputable def beacon_install_tree (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (completed : registration.CompletedBeacon)
    (owners : RegistrationNativeBeaconFrontend.State mlSource)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK)
      ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State mlSource) ×
        RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) := do
  let installed : Bool ← OracleComp.lift ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query
    (.inl (.inr (.installBeacon owner.worldOwner
      ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
      (.known completed.kernel)))))
  if installed then
    pure ((RustM.ok (some (TranscriptAuthParts.absSlice completed.application)),
      match owners[index]? with
      | none => owners
      | some current => owners.set index { current with phase := .established ⟨completed.control, completed.binding, completed.application⟩ }), environment)
  else do
    let _ ← OracleComp.lift ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query
      (.inl (.inr (.advanceOwner owner.worldOwner .aborted))))
    pure ((RustM.ok none, owners), environment)

private theorem beacon_install_source (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (completed : registration.CompletedBeacon) (owners : RegistrationNativeBeaconFrontend.State mlSource)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    ((RegistrationNativePlatformBeaconFinish.install (n := n) (KemSK := KemSK)
      index owner completed).run owners).run environment =
      beacon_install_tree (n := n) (KemSK := KemSK) index owner completed owners environment := by
  rw [RegistrationNativePlatformBeaconFinish.install_exact]
  simp only [beacon_install_tree, RegistrationNativeBeaconFrontend.effect,
    RegistrationNativeBeaconFrontend.updatePhase, RegistrationNativeBeaconFrontend.abort,
    StateT.run, state_bind_apply, state_lift_apply, state_pure_apply,
    bind_assoc, pure_bind]
  apply congrArg (fun next : Bool → OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK)
      ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State mlSource) ×
        RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) =>
    OracleComp.lift ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query
      (.inl (.inr (.installBeacon owner.worldOwner
        ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
        (.known completed.kernel))))) >>= next)
  funext installed
  cases installed <;>
    simp only [Bool.false_eq_true, reduceIte, state_seq_apply, state_bind_apply, state_lift_apply, state_pure_apply,
      state_map_apply, state_modify_apply, Functor.map_map, bind_pure_comp, map_pure, OracleComp.lift] <;> rfl

private theorem restrict_request {α : Type} (query : (EnvEffects n).Domain)
    (next : (EnvEffects n).Range query → OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) α)
    (allowed : (OracleComp.lift ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl query)) >>= next).AllQueriesSatisfy
      (OnlyWorld (KemSK := KemSK))) :
    restrict (OracleComp.lift ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl query)) >>= next) allowed =
      OracleComp.lift ((EnvEffects n).query query) >>= fun reply =>
        restrict (next reply) (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply) := rfl

private theorem restrict_of_eq {α : Type}
    (left right : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) α)
    (leftQuiet : left.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)))
    (rightQuiet : right.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) (same : left = right) :
    restrict left leftQuiet = restrict right rightQuiet := by
  subst right
  rfl

/-- Exact original Beacon installation through the World-only frontend at either concrete or hidden routing, retaining every reply and owner update. -/
theorem beacon_install_world (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (completed : registration.CompletedBeacon) (slot : Option (Slot n)) (before : Tail n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend slot
      (RegistrationNativePlatformBeaconFinish.install index owner completed)
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.install_quiet index owner completed)).run before = (do
      let installed : Bool ← OracleComp.lift ((EnvEffects n).query (.inr (.installBeacon owner.worldOwner
        ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reroute slot (.known completed.kernel)))))
      if installed then
        pure (RustM.ok (some (TranscriptAuthParts.absSlice completed.application)), { before with
          beacons := match before.beacons[index]? with
            | none => before.beacons
            | some current => before.beacons.set index { current with phase := .established ⟨completed.control, completed.binding, completed.application⟩ } })
      else do
        let _ ← OracleComp.lift ((EnvEffects n).query (.inr (.advanceOwner owner.worldOwner .aborted)))
        pure (RustM.ok none, before)) := by
  change ((fun result : (RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State mlSource) ×
      RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State =>
    (result.1.1, { before with
      beacons := result.1.2
      world := RegistrationWorldAgreementCompiler.join result.2
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.localWorld before.world) })) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route slot)
        (restrict (((RegistrationNativePlatformBeaconFinish.install index owner completed).run before.beacons).run
          (RegistrationWorldAgreementCompiler.erase before.world))
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.install_quiet index owner completed _ _))) = _
  have same := beacon_install_source (n := n) (KemSK := KemSK) index owner completed
    before.beacons (RegistrationWorldAgreementCompiler.erase before.world)
  have originalQuiet := RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.install_quiet
    (n := n) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) index owner completed
    before.beacons (RegistrationWorldAgreementCompiler.erase before.world)
  have treeQuiet : (beacon_install_tree (n := n) (KemSK := KemSK) index owner completed before.beacons
      (RegistrationWorldAgreementCompiler.erase before.world)).AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)) :=
    same ▸ originalQuiet
  rw [restrict_of_eq _ _ originalQuiet treeQuiet same]
  dsimp only [beacon_install_tree] at treeQuiet ⊢
  rw [restrict_request]
  simp only [simulateQ_bind, simulateQ_spec_query, map_bind,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route]
  apply bind_congr
  intro installed
  cases installed with
  | false =>
    simp only [Bool.false_eq_true, reduceIte]
    rw [restrict_request]
    simp only [simulateQ_bind, simulateQ_spec_query, map_bind,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route]
    rfl
  | true =>
    simp only [reduceIte]
    rfl

theorem hidden_beacon_install_slot (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (completed : registration.CompletedBeacon) (slot : Slot n) (entry : Tail n mlSource KemSK P)
    (before : Control n)
    (result : (RustM (Option Pqxdh.Bytes) × Tail n mlSource KemSK P) × Control n)
    (reached : result ∈ support ((simulateQ effects
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend (some slot)
        (RegistrationNativePlatformBeaconFinish.install index owner completed)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.install_quiet index owner completed)).run entry)).run before))
    (application : Pqxdh.Bytes) (successful : result.1.1 = .ok (some application)) :
    handleSlot result.2 (.owner owner.worldOwner) = some slot := by
  rw [beacon_install_world] at reached
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run, state_bind_apply] at reached
  obtain ⟨installed, installedReached, rest⟩ := OracleComp.mem_support_bind_peel _ _ reached
  cases inserted : installed.1 with
  | false =>
    simp only [inserted, Bool.false_eq_true, reduceIte] at rest
    simp only [simulateQ_bind, simulateQ_spec_query, state_bind_apply] at rest
    obtain ⟨advanced, _, tail⟩ := OracleComp.mem_support_bind_peel _ _ rest
    simp only [simulateQ_pure, state_pure_apply, support_pure, Set.mem_singleton_iff] at tail
    cases tail
    cases successful
  | true =>
    simp only [inserted, reduceIte, simulateQ_pure, state_pure_apply,
      support_pure, Set.mem_singleton_iff] at rest
    cases rest
    change installed ∈ support (do
      let _ ← OracleComp.lift ((ServiceSpec n).query (.charge (effectKind (.inr
        (.installBeacon owner.worldOwner
          ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ (.hidden slot))))))
      (installBeacon owner.worldOwner
        ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
        (.hidden slot)).run before) at installedReached
    obtain ⟨_, _, installReached⟩ := OracleComp.mem_support_bind_peel _ _ installedReached
    simpa [inserted] using install_beacon_slots owner.worldOwner
      ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
      slot before installed installReached (.owner owner.worldOwner)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_install_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_install_slot

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_install_slot includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.installBeacon]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_world

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_world includes [BeaconcryptCore.Computational.RegistrationNativePlatformBeaconFinish.install_exact]
