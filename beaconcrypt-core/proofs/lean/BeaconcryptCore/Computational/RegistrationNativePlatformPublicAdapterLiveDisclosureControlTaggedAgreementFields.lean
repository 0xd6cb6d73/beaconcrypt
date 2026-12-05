-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementComplete
/-! The literal variable-DH control agreement collects its actual ordered replies and reaches the actual source root callback. No completed agreement, root equation or callback success is a supplied premise. This is local source liveness and does not assert a positive initialized freshness event. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementFields
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource (dhWord dh_nonzero)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource
attribute [local instance] material platform allocator ed
attribute [local irreducible] PqxdhJointGapDh.sampleScalar

open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementComplete (input input_nonzero collected)
private theorem bind_apply {S A B : Type} (work : StateT S ProbComp A)
    (next : A → StateT S ProbComp B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

theorem finish (sharedTag : RootOutput) (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) (control : pqxdh.ServerState)
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (scalar : PqxdhJointGapDh.ScalarBytes) (before : RegistrationServerRoleBackend.State) :
    ∃ completed, (simulateQ (callbacks sharedTag hmac seed)
      (RegistrationAgreementRoot.finish control authenticated (input sharedTag hmac seed packet authenticated scalar))).run before =
      pure (.ok (.ServerComplete completed), before) ∧ completed.binding = authenticated.binding ∧
      completed.pending.server_binding = authenticated.binding.server_pin.binding := by
  obtain ⟨pending, began, serverBinding, _ephemeral, _ciphertext, _identifier, _input⟩ :=
    BeaconcryptCore.Refinement.KeyAgreement.server_root_admission_refines
      (RegistrationAgreementRoot.state control authenticated (input sharedTag hmac seed packet authenticated scalar))
      control authenticated.registration authenticated.binding (input_nonzero sharedTag hmac seed control packet authenticated scalar)
  change agreement.finish_dh (RegistrationAgreementRoot.state control authenticated (input sharedTag hmac seed packet authenticated scalar)) =
    .ok (.RootKdf ⟨.Server pending authenticated.binding⟩) at began
  unfold RegistrationAgreementRoot.finish
  rw [began]
  obtain ⟨request, requested, _bytes, _info⟩ := BeaconcryptCore.Refinement.KeyAgreement.root_request_refines
    (⟨.Server pending authenticated.binding⟩ : agreement.RootKdfPending)
  rw [RegistrationAgreementExecutor.continueWith, RegistrationAgreementFinish.root_step _ _ requested]
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, root, pure_bind,
    BeaconcryptCore.Refinement.KeyAgreement.root_success_refines]
  exact ⟨_, rfl, rfl, serverBinding⟩

theorem server (sharedTag : RootOutput) (hmac : HmacSha512) (seed : PqxdhJointIdentity.IdentitySeed) (control : pqxdh.ServerState)
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before : RegistrationServerRoleBackend.State)
    (result : RustM agreement.AgreementEffect × RegistrationServerRoleBackend.State)
    (supported : result ∈ support ((simulateQ (callbacks sharedTag hmac seed)
      (RegistrationAgreementExecutor.server control .Fresh authenticated)).run before)) :
    ∃ completed, result.1 = .ok (.ServerComplete completed) ∧ completed.binding = authenticated.binding ∧
      completed.pending.server_binding = authenticated.binding.server_pin.binding := by
  rw [RegistrationAgreementRoot.server_normalized control packet authenticated] at supported
  simp only [RegistrationAgreementRoot.normalized, simulateQ_bind, StateT.run, bind_apply] at supported
  have first := collected sharedTag hmac seed packet authenticated before
  simp only [StateT.run] at first
  rw [first] at supported
  simp only [bind_map_left, mem_support_bind_iff] at supported
  obtain ⟨scalar, _sampled, continued⟩ := supported
  obtain ⟨completed, ended, binding, pendingBinding⟩ := finish sharedTag hmac seed control packet authenticated scalar ⟨some scalar⟩
  change result ∈ support ((simulateQ (callbacks sharedTag hmac seed)
    (RegistrationAgreementRoot.finish control authenticated (input sharedTag hmac seed packet authenticated scalar))).run ⟨some scalar⟩) at continued
  rw [ended] at continued
  simp only [mem_support_pure_iff] at continued
  exact ⟨completed, by cases continued; rfl, binding, pendingBinding⟩

theorem agree (sharedTag : RootOutput) (hmac : HmacSha512) {n : Nat} (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before : RegistrationServerFrontendCompiler.State n) (empty : before.consumed = [])
    (result : RustM agreement.AgreementEffect × RegistrationServerFrontendCompiler.State n)
    (supported : result ∈ support ((RegistrationServerNativeSource.agree (setup sharedTag hmac) checks (representation sharedTag hmac)
      created packet authenticated).run before)) :
    ∃ completed, result.1 = .ok (.ServerComplete completed) ∧ completed.binding = authenticated.binding ∧
      completed.pending.server_binding = authenticated.binding.server_pin.binding := by
  simp only [RegistrationServerNativeSource.agree, StateT.run, support_map] at supported
  obtain ⟨raw, called, same⟩ := supported
  rw [RegistrationReplaySchedule.begin_eq] at called
  simp only [empty, List.contains_nil, Bool.false_eq_true, ite_false] at called
  have projected : (raw.1, raw.2.auxiliary) ∈ support ((simulateQ (callbacks sharedTag hmac created.seed)
      (RegistrationAgreementExecutor.server before.control .Fresh authenticated)).run before.world.auxiliary) := by
    unfold callbacks
    rw [← world_program sharedTag hmac created.seed (RegistrationAgreementExecutor.server before.control .Fresh authenticated) before.world,
      support_map]
    exact ⟨raw, called, rfl⟩
  obtain ⟨completed, returned, binding, pendingBinding⟩ := server sharedTag hmac created.seed before.control packet authenticated before.world.auxiliary
    (raw.1, raw.2.auxiliary) projected
  exact ⟨completed, (congrArg Prod.fst same).symm.trans returned, binding, pendingBinding⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementFields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementFields.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementFields.finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementFields.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementFields.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementFields.agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementFields.agree
