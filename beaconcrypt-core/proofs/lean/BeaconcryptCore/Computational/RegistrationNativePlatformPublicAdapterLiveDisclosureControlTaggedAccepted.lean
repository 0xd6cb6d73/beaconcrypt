-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementComplete
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAuthSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityAuthSource
/-! Actual successful control acceptance runs the original pin hash, mandatory authentication, variable-DH agreement and replay/session insertion. Empty replay state comes from the separate exact initialized startup. No callback-success or root equation is a premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAccepted
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveRegistration)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
attribute [local instance] material platform allocator ed sealing
variable {n : Nat} {Reader Response : Type}
local notation "Server" => RegistrationServerFrontendCompiler.State n
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
attribute [local irreducible] RegistrationServerNativeSource.agree RegistrationServerNativeSource.retain
  RegistrationNativePlatformSourceAccept.authenticate RegistrationNativePlatformSourceBuild.pin
  RegistrationNativePlatformSourceAccept.afterPin RegistrationNativePlatformSourceAccept.accept
  RegistrationWorldAuthentication.begin RegistrationWorldAuthentication.program RegistrationNativeServerPinRecompute.native

/-- With the actual initially empty replay store, the literal postauthentication source suffix returns the newly retained session handle for every original coin draw. -/
theorem afterAuthentication (sharedTag : RootOutput) (hmac : HmacSha512) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before : Server) (empty : before.consumed = []) (previous : Unit)
    (result : (RustM (Option Nat) × Server) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformServerSdk.afterAuthentication coins (setup sharedTag hmac) checks
      (StateT.lift reserveRegistration) (representation sharedTag hmac) created packet authenticated).run before).run previous)) :
    ∃ accepted, result.1.1 = .ok (some before.sessions.length) ∧
      result.1.2.sessions[before.sessions.length]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) ∧
      accepted.binding = authenticated.binding ∧
      accepted.pending.server_binding = authenticated.binding.server_pin.binding ∧ result.1.2.pin = before.pin := by
  have reserved : (StateT.lift reserveRegistration : StateT Server (StateT Unit ProbComp) Bool) = pure true := rfl
  have normal : (RegistrationNativePlatformServerSdk.afterAuthentication coins (setup sharedTag hmac) checks
      (StateT.lift reserveRegistration) (representation sharedTag hmac) created packet authenticated).run before = (do
        let agreed ← simulateQ coins ((RegistrationServerNativeSource.agree (setup sharedTag hmac) checks (representation sharedTag hmac) created packet authenticated).run before)
        match agreed.1 with
        | .fail error => pure (.fail error, agreed.2)
        | .div => pure (.div, agreed.2)
        | .ok (.ServerComplete accepted) => simulateQ coins ((RegistrationServerNativeSource.retain created accepted).run agreed.2)
        | .ok _ => pure (.ok none, agreed.2)) := by
    simp only [RegistrationNativePlatformServerSdk.afterAuthentication, reserved, StateT.run_bind,
      StateT.run_get, pure_bind, empty, List.contains_nil, Bool.false_eq_true, ite_false,
      ite_true]
    apply bind_congr
    rintro ⟨reply, after⟩
    cases reply with
    | fail error => rfl
    | div => rfl
    | ok effect => cases effect <;> rfl
  rw [normal] at supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨agreed, called, continued⟩ := supported
  have original := RegistrationNativePlatformHashReceipt.native_support coins _ agreed.1 previous agreed.2 called
  obtain ⟨accepted, completed, actualBinding, actualServerBinding⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementFields.agree sharedTag hmac
    created packet authenticated before empty agreed.1 original
  obtain ⟨_control, samePin, sameConsumed, sameSessions⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementComplete.agree_frame sharedTag hmac created packet authenticated before agreed.1 original
  rw [completed] at continued
  change result ∈ support ((simulateQ coins ((RegistrationServerNativeSource.retain created accepted).run agreed.1.2)).run agreed.2) at continued
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.retain created accepted agreed.1.2
    (sameConsumed.trans empty)] at continued
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
  refine ⟨accepted, ?_, ?_, actualBinding, actualServerBinding, ?_⟩
  · exact (congrArg (fun value => value.1.1) continued).trans (by rw [sameSessions])
  · have slots := congrArg (fun value => value.1.2.sessions) continued
    rw [slots, sameSessions]
    simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  · exact (congrArg (fun value => value.1.2.pin) continued).trans samePin

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAccepted
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAccepted.afterAuthentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAccepted.afterAuthentication
