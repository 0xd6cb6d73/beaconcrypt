-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditInstall

set_option autoImplicit false
set_option warningAsError true

/-! Actual protocol capabilities and environment effects preserve every already-hidden handle. Appending an inactive owner keeps earlier indices; advancing or aborting changes only inactive owners; both installation reference kinds use the checked persistence laws. Public coin, hash and charge actions leave the control coordinate untouched. All support, index and phase facts are derived internally; no caller admission or state-invariant certificate is required. The exact effects wrapper normalizes away in the proof value; the controls check its exclusion and the retained actual capability computation. This is a local component of the eligible-test relation, not the full coupling or audit bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface
open PqxdhRecordLiftProtocol (Control Client ServiceSpec capability effects)
open PqxdhRecordLiftIdeal (handleSlot peerSlot ownerSlot)
open PqxdhRecordLiftWorldCompiler (Phase)
open Classical
variable {n : Nat}

private theorem lift_preserves_hidden {α : Type} (work : OracleComp (ServiceSpec n) α)
    (before : Control n) (result : α × Control n)
    (reached : result ∈ support ((StateT.lift work : Client n α).run before)) :
    ∀ handle, (handleSlot before handle).isSome → (handleSlot result.2 handle).isSome := by
  simp only [StateT.run, StateT.lift, bind_pure_comp, support_map] at reached
  obtain ⟨_, _, found⟩ := reached
  cases found
  exact fun _ prior => prior

theorem capability_preserves_hidden (query : (CapabilitySpec n).Domain)
    (before : Control n) (result : (CapabilitySpec n).Range query × Control n)
    (reached : result ∈ support ((capability query).run before)) :
    ∀ handle, (handleSlot before handle).isSome → (handleSlot result.2 handle).isSome := by
  cases query with
  | peerPresent keyId =>
    simp only [capability, StateT.run, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact fun _ prior => prior
  | ownerPresent owner =>
    simp only [capability, StateT.run, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact fun _ prior => prior
  | appendOwner pin roots phase =>
    simp only [capability, StateT.run, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    intro handle prior
    cases handle with
    | peer keyId => simpa [handleSlot, peerSlot] using prior
    | owner other =>
      cases found : before.owners[other]? with
      | none => simp [handleSlot, ownerSlot, found] at prior
      | some current =>
        have bound : other < before.owners.length := (List.getElem?_eq_some_iff.mp found).1
        simpa [handleSlot, ownerSlot, List.getElem?_append, bound] using prior
  | advanceOwner owner phase =>
    cases found : before.owners[owner]? with
    | none =>
      simp only [capability, StateT.run, found, support_pure, Set.mem_singleton_iff] at reached
      cases reached
      exact fun _ prior => prior
    | some current =>
      cases current with
      | established shell stored =>
        simp only [capability, StateT.run, found, support_pure, Set.mem_singleton_iff] at reached
        cases reached
        exact fun _ prior => prior
      | inactive old =>
        simp only [capability, StateT.run, found] at reached
        split at reached
        · simp only [support_pure, Set.mem_singleton_iff] at reached
          cases reached
          intro handle prior
          cases handle with
          | peer keyId => simpa [handleSlot, peerSlot] using prior
          | owner other =>
            by_cases same : other = owner
            · subst other
              simp [handleSlot, ownerSlot, found, Phase.origin] at prior
            · simpa [handleSlot, ownerSlot, same, Ne.symm same] using prior
        · simp only [support_pure, Set.mem_singleton_iff] at reached
          cases reached
          exact fun _ prior => prior
  | installServer keyId binding reference =>
    exact install_server_preserves_hidden keyId binding reference before result reached
  | installBeacon owner shell reference =>
    exact install_beacon_preserves_hidden owner shell reference before result reached
  | hash bytes =>
    exact lift_preserves_hidden (OracleComp.lift ((ServiceSpec n).query (.hash bytes)))
      before result reached

theorem effects_preserves_hidden (query : (EnvEffects n).Domain)
    (before : Control n) (result : (EnvEffects n).Range query × Control n)
    (reached : result ∈ support ((effects query).run before)) :
    ∀ handle, (handleSlot before handle).isSome → (handleSlot result.2 handle).isSome := by
  cases query with
  | inl coin =>
    change result ∈ support (do
      let _ ← OracleComp.lift ((ServiceSpec n).query (.charge (effectKind (.inl coin))))
      let value ← OracleComp.lift ((ServiceSpec n).query (.coin coin))
      pure (value, before)) at reached
    obtain ⟨_, _, tail⟩ := OracleComp.mem_support_bind_peel _ _ reached
    obtain ⟨_, _, found⟩ := OracleComp.mem_support_bind_peel _ _ tail
    simp only [support_pure, Set.mem_singleton_iff] at found
    cases found
    exact fun _ prior => prior
  | inr request =>
    change result ∈ support (do
      let _ ← OracleComp.lift ((ServiceSpec n).query (.charge (effectKind (.inr request))))
      (capability request).run before) at reached
    obtain ⟨_, _, found⟩ := OracleComp.mem_support_bind_peel _ _ reached
    exact capability_preserves_hidden request before result found

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.capability_preserves_hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.capability_preserves_hidden

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.capability_preserves_hidden includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.capability]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.effects_preserves_hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.effects_preserves_hidden

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.effects_preserves_hidden includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.capability]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.effects_preserves_hidden excludes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.effects]

/-! Actual record send/receive operations retain the stored kernel origin on every supported result. Known kernels remain known; hidden kernels retain the same slot even when the underlying kernel or optional record outcome changes. Empty/malformed/rejected owner records and publication keep that origin as well. No callback, cryptographic success or caller state-invariant certificate is assumed. The owner wrappers normalize away from proof values; controls retain the actual kernel leaves and record wrapper exclusions. These local frame laws support later hidden-slot persistence; they do not prove the eligible-test coupling, unused-seed audit or its bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftProtocol (ServiceSpec kernelSend kernelReceive ownerSend ownerReceive ownerStep ownerRun)
open PqxdhRecordLiftWorldCompiler (StoredKernel Owner)
open Classical
variable {n : Nat}

theorem kernel_send_origin (stored : StoredKernel n) (context : RawCtxSourceSend.SealContext)
    (result : StoredKernel n × Option RawCtxSourceSend.Encrypted)
    (reached : result ∈ support (kernelSend stored context)) :
    result.1.origin = stored.origin := by
  cases stored <;> simp only [kernelSend, bind_pure_comp, support_map] at reached
  all_goals
    obtain ⟨_, _, found⟩ := reached
    cases found
    rfl

theorem kernel_receive_origin (stored : StoredKernel n) (target : Std.U64)
    (context : RawCtxWholeOwner.OpenContext)
    (result : StoredKernel n × core.option.Option RawCtxWholeOwner.Decrypted)
    (reached : result ∈ support (kernelReceive stored target context)) :
    result.1.origin = stored.origin := by
  cases stored <;> simp only [kernelReceive, bind_pure_comp, support_map] at reached
  all_goals
    obtain ⟨_, _, found⟩ := reached
    cases found
    rfl

theorem owner_send_origin (sender : Std.U64) (plaintext : Pqxdh.Bytes) (owner : Owner n)
    (result : Option RawCtxSourceSend.Encrypted × Owner n)
    (reached : result ∈ support (ownerSend sender plaintext owner)) :
    result.2.kernel.origin = owner.kernel.origin := by
  simp only [ownerSend] at reached
  split at reached
  · simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    rfl
  · simp only [bind_pure_comp, support_map] at reached
    obtain ⟨next, nextReached, found⟩ := reached
    cases found
    exact kernel_send_origin owner.kernel _ next nextReached

theorem owner_receive_origin (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes) (owner : Owner n)
    (result : core.option.Option RawCtxWholeOwner.Decrypted × Owner n)
    (reached : result ∈ support (ownerReceive decode raw owner)) :
    result.2.kernel.origin = owner.kernel.origin := by
  simp only [ownerReceive] at reached
  split at reached
  · simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    rfl
  · split at reached
    · simp only [support_pure, Set.mem_singleton_iff] at reached
      cases reached
      rfl
    · split at reached
      · simp only [bind_pure_comp, support_map] at reached
        obtain ⟨next, nextReached, found⟩ := reached
        cases found
        exact kernel_receive_origin owner.kernel _ _ next nextReached
      · simp only [support_pure, Set.mem_singleton_iff] at reached
        cases reached
        rfl

private theorem owner_step_origin (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : Owner n)
    (result : RawCtxMixedOwner.SourceSpec.Range query × Owner n)
    (reached : result ∈ support (ownerStep sender decode query owner)) :
    result.2.kernel.origin = owner.kernel.origin := by
  cases query with
  | inl plaintext => exact owner_send_origin sender plaintext owner result reached
  | inr raw => exact owner_receive_origin decode raw owner result reached

theorem owner_run_origin (tag : PqxdhDeploymentInterface.FrameTag) (sender : Std.U64)
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : Owner n)
    (result : RawCtxMixedOwner.SourceSpec.Range query × Owner n)
    (reached : result ∈ support (ownerRun tag sender decode query owner)) :
    result.2.kernel.origin = owner.kernel.origin := by
  change result ∈ support (do
    let next ← ownerStep sender decode query owner
    let _ ← OracleComp.lift ((ServiceSpec n).query (.publish tag))
    pure next) at reached
  obtain ⟨next, nextReached, tail⟩ := OracleComp.mem_support_bind_peel _ _ reached
  obtain ⟨_, _, found⟩ := OracleComp.mem_support_bind_peel _ _ tail
  simp only [support_pure, Set.mem_singleton_iff] at found
  cases found
  exact owner_step_origin sender decode query owner result nextReached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.kernel_send_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.kernel_send_origin

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.kernel_send_origin includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.kernelSend]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.kernel_receive_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.kernel_receive_origin

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.kernel_receive_origin includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.kernelReceive]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.owner_send_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.owner_send_origin

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.owner_send_origin includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.kernelSend]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.owner_send_origin excludes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.ownerSend]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.owner_receive_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.owner_receive_origin

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.owner_receive_origin includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.kernelReceive]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.owner_receive_origin excludes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.ownerReceive]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.owner_run_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.owner_run_origin

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.owner_run_origin excludes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.ownerRun]

/-! Actual World record handlers preserve the whole handle-slot map, while Server initialization preserves every already-hidden handle. Peer and owner kernel updates use the supported actual owner-run origin law; malformed routes, absent peers/owners and inactive owners retain the map. Lookup bounds and all frame facts are derived inside the proofs, without caller admission or state-invariant certificates. These are local World components, not the eligible-test coupling, unused-seed audit or its probability bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftProtocol (Control initializeServer serverStep beaconStep)
open PqxdhRecordLiftWorldCompiler (Peer Server Owner Phase serverOwner beaconOwner)
open PqxdhRecordLiftIdeal (handleSlot peerSlot ownerSlot)
open Classical
variable {n : Nat}

private theorem peer_update_slots (before : Control n) (server : Server n)
    (serverFound : before.server = some server) (keyId : Std.U64) (peer : Peer n)
    (peerFound : server.peers keyId = some peer) (next : Owner n)
    (origin : next.kernel.origin = peer.kernel.origin) :
    ∀ handle, handleSlot { before with server := some { server with
      peers := Function.update server.peers keyId (some { peer with kernel := next.kernel })
      rawAttempts := next.rawAttempts } } handle = handleSlot before handle := by
  intro handle
  cases handle with
  | peer other =>
    by_cases same : other = keyId
    · subst other
      simp [handleSlot, peerSlot, serverFound, peerFound, origin]
    · simp [handleSlot, peerSlot, serverFound, same]
  | owner other => rfl

theorem initialize_server_preserves_hidden
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (before : Control n) (result : Unit × Control n)
    (reached : result ∈ support ((initializeServer created).run before)) :
    ∀ handle, (handleSlot before handle).isSome → (handleSlot result.2 handle).isSome := by
  cases serverFound : before.server with
  | some server =>
    simp only [initializeServer, StateT.run, serverFound, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact fun _ prior => prior
  | none =>
    simp only [initializeServer, StateT.run, serverFound, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    intro handle prior
    cases handle with
    | peer keyId => simp [handleSlot, peerSlot, serverFound] at prior
    | owner other => exact prior

theorem server_step_slots (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : Control n)
    (result : RawCtxServerMixed.SourceSpec.Range query × Control n)
    (reached : result ∈ support ((serverStep decode route query).run before)) :
    ∀ handle, handleSlot result.2 handle = handleSlot before handle := by
  cases serverFound : before.server with
  | none =>
    cases query <;>
      simp only [serverStep, StateT.run, serverFound, support_pure, Set.mem_singleton_iff] at reached
    all_goals
      cases reached
      exact fun _ => rfl
  | some server =>
    cases query with
    | inl input =>
      obtain ⟨plaintext, keyId⟩ := input
      cases peerFound : server.peers keyId with
      | none =>
        simp only [serverStep, StateT.run, serverFound, peerFound, support_pure, Set.mem_singleton_iff] at reached
        cases reached
        exact fun _ => rfl
      | some peer =>
        simp only [serverStep, StateT.run, serverFound, peerFound, bind_pure_comp, support_map] at reached
        obtain ⟨next, nextReached, found⟩ := reached
        cases found
        apply peer_update_slots before server serverFound keyId peer peerFound next.2
        exact owner_run_origin _ _ _ _ _ next nextReached
    | inr raw =>
      cases routeFound : route raw with
      | none =>
        simp only [serverStep, StateT.run, serverFound, routeFound, support_pure, Set.mem_singleton_iff] at reached
        cases reached
        intro handle
        cases handle with
        | peer other => simp [handleSlot, peerSlot, serverFound]
        | owner other => rfl
      | some keyId =>
        cases peerFound : server.peers keyId with
        | none =>
          simp only [serverStep, StateT.run, serverFound, routeFound, peerFound, support_pure, Set.mem_singleton_iff] at reached
          cases reached
          intro handle
          cases handle with
          | peer other => simp [handleSlot, peerSlot, serverFound]
          | owner other => rfl
        | some peer =>
          simp only [serverStep, StateT.run, serverFound, routeFound, peerFound, bind_pure_comp, support_map] at reached
          obtain ⟨next, nextReached, found⟩ := reached
          cases found
          apply peer_update_slots before server serverFound keyId peer peerFound next.2
          exact owner_run_origin _ _ _ _ _ next nextReached

theorem beacon_step_slots (decode : RawCtxReceive.FrameDecoder) (owner : Nat)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (before : Control n)
    (result : RawCtxMixedOwner.SourceSpec.Range query × Control n)
    (reached : result ∈ support ((beaconStep decode owner query).run before)) :
    ∀ handle, handleSlot result.2 handle = handleSlot before handle := by
  cases ownerFound : before.owners[owner]? with
  | none =>
    simp only [beaconStep, StateT.run, ownerFound, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact fun _ => rfl
  | some phase =>
    cases phase with
    | inactive phase =>
      cases query <;>
        simp only [beaconStep, StateT.run, ownerFound, support_pure, Set.mem_singleton_iff] at reached
      all_goals
        cases reached
        exact fun _ => rfl
    | established shell kernel =>
      simp only [beaconStep, StateT.run, ownerFound, bind_pure_comp, support_map] at reached
      obtain ⟨next, nextReached, found⟩ := reached
      cases found
      have origin : next.2.kernel.origin = kernel.origin := owner_run_origin _ _ _ _ _ next nextReached
      have bound : owner < before.owners.length := (List.getElem?_eq_some_iff.mp ownerFound).1
      have ownerAt : before.owners[owner] = .established shell kernel :=
        (List.getElem?_eq_some_iff.mp ownerFound).2
      intro handle
      cases handle with
      | peer keyId => rfl
      | owner other =>
        by_cases same : other = owner
        · subst other
          simp [handleSlot, ownerSlot, Phase.origin, bound, ownerAt, origin]
        · simp [handleSlot, ownerSlot, Ne.symm same]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.initialize_server_preserves_hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.initialize_server_preserves_hidden

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.initialize_server_preserves_hidden includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.initializeServer]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_step_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_step_slots

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_step_slots includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.kernelSend,
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.kernelReceive]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_step_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_step_slots

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_step_slots includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.kernelSend,
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.kernelReceive]

/-! Every actual World query preserves the presence of all already-hidden handles, including initialization, effects and complete Server/Beacon record operations. The arbitrary adaptive World schedule inherits this property through the actual supported intermediate states. The proof supplies the invariant internally; no caller invariant, admission, frame, source or slot certificate is required. This is persistence only: eligible initial presence, the actual OnTests coupling, unused-seed audit and its bound remain separate obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftProtocol (Control handler schedule)
open PqxdhRecordLiftInterface (WorldSpec)
open PqxdhRecordLiftIdeal (handleSlot)
open Classical
variable {n : Nat}

theorem handler_preserves_hidden (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (query : (WorldSpec n).Domain) (before : Control n)
    (result : (WorldSpec n).Range query × Control n)
    (reached : result ∈ support ((handler decode route query).run before)) :
    ∀ handle, (handleSlot before handle).isSome → (handleSlot result.2 handle).isSome := by
  rcases query with created | query | (query | raw) | ⟨owner, query | raw⟩
  · exact initialize_server_preserves_hidden created before result reached
  · exact effects_preserves_hidden query before result reached
  · intro handle prior
    rwa [server_step_slots decode route (.inl query) before result reached handle]
  · intro handle prior
    rwa [server_step_slots decode route (.inr raw) before result reached handle]
  · intro handle prior
    rwa [beacon_step_slots decode owner (.inl query) before result reached handle]
  · intro handle prior
    rwa [beacon_step_slots decode owner (.inr raw) before result reached handle]

theorem schedule_preserves_hidden {α : Type}
    (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (client : OracleComp (WorldSpec n) α) (before : Control n) (result : α × Control n)
    (reached : result ∈ support (schedule decode route client before)) :
    ∀ handle, (handleSlot before handle).isSome → (handleSlot result.2 handle).isSome := by
  exact simulateQ_run_preserves_inv_of_query (handler decode route)
    (fun current => ∀ handle, (handleSlot before handle).isSome → (handleSlot current handle).isSome)
    (fun query current prior next nextReached handle old =>
      handler_preserves_hidden decode route query current next nextReached handle (prior handle old))
    client before (fun _ prior => prior) result reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.handler_preserves_hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.handler_preserves_hidden

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.handler_preserves_hidden includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.initializeServer,
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.capability,
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.kernelSend,
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.kernelReceive]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.schedule_preserves_hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.schedule_preserves_hidden

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.schedule_preserves_hidden includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.initializeServer,
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.capability,
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.kernelSend,
  BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.kernelReceive]
