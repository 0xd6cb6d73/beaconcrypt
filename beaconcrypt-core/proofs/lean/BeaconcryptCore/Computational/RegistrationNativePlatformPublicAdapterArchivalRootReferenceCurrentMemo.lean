-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo
/-! The complete actual Current client preserves coherent live reference storage through its literal pin, authentication, replay and reservation branches. View metadata comes from the same persistent root-free store. Other source effects retain their full separate state; neither roots nor the private memo are returned to the executable client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo
open PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent (Boundary Request Spec)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo (State WellFormed)
variable {World S A : Type}

private theorem bind_apply {T X Y : Type} (work : StateT T ProbComp X)
    (next : X → StateT T ProbComp Y) (before : T) :
    (work >>= next) before = work before >>= fun actual => next actual.1 actual.2 := rfl

noncomputable def handler (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (side : QueryImpl Boundary (StateT S ProbComp)) : QueryImpl Spec (StateT (State World S) ProbComp)
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.handler hmac other query
  | .inr .view => fun before => pure (⟨before.2.1.control, before.2.1.consumed⟩, before)
  | .inr query => fun before => (fun actual => (actual.1, (before.1, (before.2.1, actual.2)))) <$>
      (side query).run before.2.2

private theorem retain_program (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (side : QueryImpl Boundary (StateT S ProbComp))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec A) :
    simulateQ (handler hmac other side) (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift work) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.handler (World := World) hmac other) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift,
    simulateQ_spec_query, handler]

private theorem begin_keeps (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (side : QueryImpl Boundary (StateT S ProbComp)) (authenticated : registration.AuthenticatedInit)
    (before : State World S) (result : RustM (Option Nat) × State World S)
    (prior : WellFormed hmac before)
    (supported : result ∈ support ((simulateQ (handler hmac other side)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated)).run before)) :
    WellFormed hmac result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_bind, simulateQ_spec_query, handler, StateT.run, bind_apply, pure_bind] at supported
  split at supported
  · simp only [simulateQ_pure] at supported
    cases supported
    exact prior
  · rw [retain_program] at supported
    exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.client
      hmac other before.2.1.control .Fresh authenticated before result prior supported

private def Keeps (hmac : HmacSha512) (work : StateT (State World S) ProbComp A) : Prop :=
  ∀ before result, WellFormed hmac before → result ∈ support (work.run before) → WellFormed hmac result.2

private theorem pure_keeps (hmac : HmacSha512) (value : A) :
    Keeps (World := World) (S := S) hmac (pure value) := by
  intro before result prior supported
  rw [StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  exact prior

private theorem bind_keeps {B : Type} (hmac : HmacSha512)
    (work : StateT (State World S) ProbComp A) (next : A → StateT (State World S) ProbComp B)
    (first : Keeps hmac work) (rest : ∀ value, Keeps hmac (next value)) : Keeps hmac (work >>= next) := by
  intro before result prior supported
  rw [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, called, continued⟩ := supported
  exact rest actual.1 actual.2 result (first before actual prior called) continued

private theorem boundary_keeps (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (side : QueryImpl Boundary (StateT S ProbComp)) (request : Request) :
    Keeps (World := World) hmac (handler hmac other side (.inr request)) := by
  intro before result prior supported
  cases request <;> simp only [handler, StateT.run, support_map, mem_support_pure_iff] at supported
  case view => cases supported; exact prior
  all_goals
    obtain ⟨actual, _called, same⟩ := supported
    cases same
    exact prior

private theorem afterAuthentication_keeps (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (side : QueryImpl Boundary (StateT S ProbComp)) (authenticated : registration.AuthenticatedInit) :
    Keeps (World := World) hmac (simulateQ (handler hmac other side)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_bind, simulateQ_spec_query]
  apply bind_keeps hmac _ _ (boundary_keeps hmac other side .view)
  intro viewed
  split_ifs
  · simpa only [simulateQ_pure] using pure_keeps (World := World) (S := S) hmac (.ok none : RustM (Option Nat))
  · simp only [simulateQ_bind, simulateQ_spec_query]
    apply bind_keeps hmac _ _ (boundary_keeps hmac other side .reserve)
    intro admitted
    cases admitted with
    | false => exact pure_keeps hmac (.ok none : RustM (Option Nat))
    | true => exact begin_keeps hmac other side authenticated

private theorem afterPin_keeps (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (side : QueryImpl Boundary (StateT S ProbComp)) (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Keeps (World := World) hmac (simulateQ (handler hmac other side)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)) := by
  cases pin with
  | fail error => exact pure_keeps hmac (.fail error : RustM (Option Nat))
  | div => exact pure_keeps hmac (.div : RustM (Option Nat))
  | ok optional =>
    cases optional with
    | none => exact pure_keeps hmac (.ok none : RustM (Option Nat))
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
        simulateQ_bind, simulateQ_spec_query]
      apply bind_keeps hmac _ _ (boundary_keeps hmac other side (.authenticate pin packet))
      intro checked
      cases checked with
      | fail error => exact pure_keeps hmac (.fail error : RustM (Option Nat))
      | div => exact pure_keeps hmac (.div : RustM (Option Nat))
      | ok pair =>
        rcases pair with ⟨events, authentication⟩
        cases authentication
        case Accepted authenticated => exact afterAuthentication_keeps hmac other side authenticated
        all_goals exact pure_keeps hmac (.ok none : RustM (Option Nat))

private theorem accept_keeps (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (side : QueryImpl Boundary (StateT S ProbComp)) (packet : registration.InitPacket) :
    Keeps (World := World) hmac (simulateQ (handler hmac other side)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept packet)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_bind, simulateQ_spec_query]
  exact bind_keeps hmac _ _ (boundary_keeps hmac other side .pin) (afterPin_keeps hmac other side packet)

/-- The complete literal typed Current callback preserves the same coherent root memo and persistent live token references through every authentication/replay/admission/SDK result. -/
theorem typedAccept (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (side : QueryImpl Boundary (StateT S ProbComp)) (packet : registration.InitPacket)
    (before : State World S) (result : RustM (Option Nat) × State World S)
    (prior : WellFormed hmac before)
    (supported : result ∈ support ((simulateQ (handler hmac other side)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run before)) :
    WellFormed hmac result.2 := by
  have kept : Keeps (World := World) hmac (simulateQ (handler hmac other side)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)) := by
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
      simulateQ_bind, simulateQ_spec_query]
    exact bind_keeps hmac _ _ (boundary_keeps hmac other side .tick)
      (fun _ => accept_keeps hmac other side packet)
  exact kept before result prior supported

/-- Literal empty reference/token histories establish the complete typed callback invariant without a supplied initial consistency policy. -/
theorem cold_typedAccept (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (side : QueryImpl Boundary (StateT S ProbComp))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (consumed : RegistrationReplaySchedule.State) (world : World) (source : S)
    (packet : registration.InitPacket) (result : RustM (Option Nat) × State World S)
    (supported : result ∈ support ((simulateQ (handler hmac other side)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.cold
          cache roots control pin consumed world source))) :
    WellFormed hmac result.2 := by
  apply typedAccept hmac other side packet _ result ?_ supported
  constructor
  · intro _ impossible
    cases impossible
  · intro _ impossible
    cases impossible

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.typedAccept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.typedAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.cold_typedAccept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.cold_typedAccept
