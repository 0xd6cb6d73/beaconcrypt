-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionProgram
/-! The literal source admission can issue a root query only for a protected pre-clear input after its fixed first-DH callback has succeeded. This free-program certificate retains optional primitive failures, arbitrary other DH/KEM replies and actual root refusal. The fixed-DH specialization is private source analysis, not an executable entropy reduction. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionRoot
open RegistrationAgreementExecutor (Spec)
open RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionProgram (force)

def Allowed (target : Option PqxdhJointIdentity.DhOutput) : Spec.Domain → Prop
  | .root request => RegistrationNativeRelatedFamily.Protected target (absBytes request.input)
  | _ => True

/-- Every emitted literal root getter uses the actual builder's protected pre-clear input. Invalid DH admission emits no root, and the root's optional reply remains arbitrary. -/
theorem finish_allowed (joint : PqxdhJointIdentity.Primitives) (seed : PqxdhJointIdentity.IdentitySeed)
    (control : pqxdh.ServerState) (binding : session.RegistrationBinding)
    (input : PqxdhServerRootPreparation.Inputs registration.InitPacket Unit PqxdhBeaconPhase2Preparation.Word32)
    (target : Option PqxdhJointIdentity.DhOutput)
    (first : target = some (PqxdhPhase2InputBytes.word input.first)) :
    (simulateQ (force joint seed) (RegistrationAgreementFinish.finishSource control binding input)).AllQueriesSatisfy (Allowed target) := by
  obtain ⟨accepted, returned⟩ := BeaconcryptCore.PanicFreedom.server_accept_ok control
    (PqxdhProtocolAcceptance.verified input.verified.identity input.verified.keys) .Fresh binding.server_pin.binding
    ⟨input.ephemeral.publicKey, input.ciphertext⟩ (PqxdhServerRelatedRootInput.secrets input)
  have actual : PqxdhServerRelatedRootInput.accept control binding.server_pin.binding input = .ok accepted := returned
  cases accepted with
  | Err error =>
    simp only [RegistrationAgreementFinish.finishSource, actual, RegistrationAgreementExecutor.continueWith,
      simulateQ_pure, allQueriesSatisfy_pure]
  | Ok pair =>
    rcases pair with ⟨next, original⟩
    have bytes := RegistrationNativeAgreementInputReceipt.server_bytes control next binding.server_pin.binding input original actual
    have guarded : RegistrationNativeRelatedFamily.Protected target (absBytes original.root_key_input.bytes) := by
      rw [RegistrationNativeRelatedFamily.Protected, first, bytes,
        RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInput.first_word]
      exact ⟨rfl, rfl⟩
    have requested : (⟨.Server original binding⟩ : agreement.RootKdfPending).request =
        .ok ⟨original.root_key_input.bytes, pqxdh.PQXDH_INFO⟩ := by
      simp only [agreement.RootKdfPending.request, pqxdh.PendingServerRegistration.impl.root_key_input,
        pqxdh.RootKeyInput.as_bytes, bind_tc_ok]
    simp only [RegistrationAgreementFinish.finishSource, actual, RegistrationAgreementExecutor.continueWith]
    rw [RegistrationAgreementFinish.root_step _ _ requested]
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, force,
      allQueriesSatisfy_query_bind_iff, allQueriesSatisfy_pure]
    exact ⟨guarded, fun _ => trivial⟩

private theorem support_simulation {J K A : Type} {spec : OracleSpec J} {other : OracleSpec K}
    (implementation : QueryImpl spec (OracleComp other)) (work : OracleComp spec A) :
    support (simulateQ implementation work) ⊆ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => intro _ supported; exact supported
  | query_bind query next ih =>
    intro value supported
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at supported
    obtain ⟨reply, _called, continued⟩ := supported
    rw [mem_support_bind_iff]
    exact ⟨reply, mem_support_query query reply, ih reply continued⟩

private theorem bind_allowed {J A B : Type} {spec : OracleSpec J} (predicate : spec.Domain → Prop)
    (work : OracleComp spec A) (next : A → OracleComp spec B)
    (first : work.AllQueriesSatisfy predicate)
    (later : ∀ value ∈ support work, (next value).AllQueriesSatisfy predicate) :
    (work >>= next).AllQueriesSatisfy predicate := by
  induction work using OracleComp.inductionOn with
  | pure value =>
    simp only [pure_bind]
    exact later value (by simp only [mem_support_pure_iff])
  | query_bind query continued ih =>
    rw [bind_assoc, allQueriesSatisfy_query_bind_iff]
    have firstParts := (allQueriesSatisfy_query_bind_iff _ _ _).mp first
    refine ⟨firstParts.1, fun reply => ih reply (firstParts.2 reply) ?_⟩
    intro value supported
    exact later value (by rw [mem_support_bind_iff]; exact ⟨reply, mem_support_query query reply, supported⟩)

private theorem callbacks_allowed (joint : PqxdhJointIdentity.Primitives) (seed : PqxdhJointIdentity.IdentitySeed)
    (target : Option PqxdhJointIdentity.DhOutput) (query : (PqxdhServerRootPreparation.Spec registration.InitPacket Unit PqxdhBeaconPhase2Preparation.Word32).Domain) :
    (simulateQ (force joint seed) (RegistrationAgreementRoot.callbacks query)).AllQueriesSatisfy (Allowed target) := by
  cases query <;> simp [RegistrationAgreementRoot.callbacks, force, Allowed, simulateQ_map]
  all_goals
    apply (isQueryBound_map_iff _ _ () _ _).2
    exact (allQueriesSatisfy_query_iff _ _).2 trivial

private theorem prefix_allowed (joint : PqxdhJointIdentity.Primitives) (seed : PqxdhJointIdentity.IdentitySeed)
    (target : Option PqxdhJointIdentity.DhOutput)
    (verified : PqxdhServerRootPreparation.Verified registration.InitPacket) :
    (simulateQ (force joint seed) (simulateQ RegistrationAgreementRoot.callbacks
      (PqxdhServerRootPreparation.collectVerified verified))).AllQueriesSatisfy (Allowed target) := by
  generalize PqxdhServerRootPreparation.collectVerified verified = work
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, allQueriesSatisfy_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (callbacks_allowed joint seed target query) ih

/-- Every root request of the literal Server agreement is protected in the fixed-DH source specialization. Successful collection derives the protected word, and actual core admission derives the root input internally. -/
theorem server_allowed (joint : PqxdhJointIdentity.Primitives) (dh : PqxdhJointGapDh.DhInterface joint)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (control : pqxdh.ServerState) (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (selected : (RegistrationRootInput.verified packet authenticated).keys.prekey = dh.publicKey scalar) :
    (simulateQ (force joint seed) (RegistrationAgreementExecutor.server control .Fresh authenticated)).AllQueriesSatisfy
      (Allowed (joint.staticDh seed (dh.publicKey scalar))) := by
  rw [RegistrationAgreementRoot.server_normalized control packet authenticated]
  simp only [RegistrationAgreementRoot.normalized, simulateQ_bind]
  apply bind_allowed _ _ _ (prefix_allowed joint seed _ _)
  intro input supported
  cases input with
  | none => simp only [simulateQ_pure, allQueriesSatisfy_pure]
  | some input =>
    have first := RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionProgram.collected_first
      joint dh seed scalar (RegistrationRootInput.verified packet authenticated) input supported selected
    have original := support_simulation (force joint seed) _ supported
    have reached := support_simulation RegistrationAgreementRoot.callbacks _ original
    have fields := RegistrationRootInput.collected_verified (RegistrationRootInput.verified packet authenticated) input reached
    have credential : PqxdhProtocolAcceptance.verified input.verified.identity input.verified.keys = authenticated.registration := by
      rw [fields]
      exact RegistrationRootInput.verified_native packet authenticated
    simp only
    rw [RegistrationAgreementFinish.finish_source control authenticated input credential]
    exact finish_allowed joint seed control authenticated.binding input _ first

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionRoot.finish_allowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionRoot.finish_allowed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionRoot.server_allowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionRoot.server_allowed
