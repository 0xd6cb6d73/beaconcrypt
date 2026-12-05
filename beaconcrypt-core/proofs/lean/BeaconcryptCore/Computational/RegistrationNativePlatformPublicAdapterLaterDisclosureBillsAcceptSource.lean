-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFrontend
/-! The literal root-reference Current Accept source asks for at most one Init authentication. Replay checks, reservation, agreement and one-use retention do not repeat that request. All native optional replies remain unrestricted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- Exactly the mandatory Init authentication request of the literal root-reference Current source. -/
def AcceptAuthentication : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain → Prop
  | .inr (.authenticate _ _) => True
  | _ => False
/-- Current authentication tags are decidable from the public source request constructor. -/
instance acceptAuthenticationDecidable : DecidablePred AcceptAuthentication := fun query => by
  cases query with
  | inl query => simp only [AcceptAuthentication]; infer_instance
  | inr query => cases query <;> simp only [AcceptAuthentication] <;> infer_instance

private theorem retain_auth_zero {X : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec X) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift work).IsQueryBoundP AcceptAuthentication 0 := by
  apply (isQueryBoundP_false work 0).simulateQ_of_step
  · intro _ impossible; exact impossible.elim
  · intro query _
    simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, AcceptAuthentication]

private theorem begin_auth_zero (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated).IsQueryBoundP AcceptAuthentication 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin
  apply isQueryBoundP_bind (n := 0) (m := 0)
  · simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, AcceptAuthentication]
  · intro before _
    split
    · trivial
    · exact retain_auth_zero _

private theorem after_auth_zero (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated).IsQueryBoundP AcceptAuthentication 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication
  apply isQueryBoundP_bind (n := 0) (m := 0)
  · simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, AcceptAuthentication]
  · intro before _
    split
    · trivial
    · apply isQueryBoundP_bind (n := 0) (m := 0)
      · simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, AcceptAuthentication]
      · intro admitted _
        split
        · exact begin_auth_zero authenticated
        · trivial

private theorem after_pin_auth_one (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin).IsQueryBoundP AcceptAuthentication 1 := by
  cases pin with
  | fail error | div => trivial
  | ok optional => cases optional with
    | none => trivial
    | some pin =>
      unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin
      apply isQueryBoundP_bind (n := 1) (m := 0)
      · simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, AcceptAuthentication]
      · intro checked _
        cases checked with
        | fail error | div => trivial
        | ok result =>
          rcases result with ⟨events, result⟩
          cases result with
          | Accepted authenticated => exact after_auth_zero authenticated
          | _ => trivial

/-- The complete actual typed Current Accept source performs at most one Init authentication, including every pin, replay, reservation and agreement branch. -/
theorem typed_accept_auth_bound (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet).IsQueryBoundP AcceptAuthentication 1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
  apply isQueryBoundP_bind (n := 0) (m := 1)
  · simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, AcceptAuthentication]
  · intro _ _
    unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept
    apply isQueryBoundP_bind (n := 0) (m := 1)
    · simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, AcceptAuthentication]
    · intro pin _
      exact after_pin_auth_one packet pin

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.AcceptAuthentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.AcceptAuthentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.acceptAuthenticationDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.acceptAuthenticationDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.typed_accept_auth_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.typed_accept_auth_bound
