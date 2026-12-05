-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent
/-! Private reference invariants through actual Current admission. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent (Boundary Spec)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver (Extra Full)
variable {World S : Type}

noncomputable def handler (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp)) :
    QueryImpl Spec (StateT (Full (World := World) (S := S)) ProbComp)
  | .inl query => RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.handler hmac other query
  | .inr query => fun before => (fun result => (result.1, (before.1, result.2))) <$> (boundary query).run before.2

def Invariant (hmac : HmacSha512) (state : Full (World := World) (S := S)) : Prop :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid hmac state.1.1 ∧
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Used state.1.1 state.1.2 ∧
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced state.1.1 state.2.1

def BoundaryPreserved (boundary : QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp)) : Prop :=
  ∀ query before result, result ∈ support ((boundary query).run before) → result.2.1.sessions = before.1.sessions

theorem boundary_invariant (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : BoundaryPreserved boundary) (query : Boundary.Domain)
    (before : Full (World := World) (S := S)) (result : Boundary.Range query × Full (World := World) (S := S))
    (inv : Invariant hmac before)
    (called : result ∈ support ((handler hmac other boundary (.inr query)).run before)) : Invariant hmac result.2 := by
  simp only [handler, StateT.run, support_map, Set.mem_image] at called
  obtain ⟨actual, supported, same⟩ := called
  cases same
  refine ⟨inv.1, inv.2.1, ?_⟩
  intro ready present
  rw [preserves query before.2 actual supported] at present
  exact inv.2.2 ready present


theorem retain_program (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp))
    {Value : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec Value) :
    simulateQ (handler hmac other boundary) (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift work) =
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.handler hmac other) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query before
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, simulateQ_spec_query, handler]

theorem begin_retained (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.SessionsPreserved other)
    (boundaryPreserves : BoundaryPreserved boundary) (authenticated : registration.AuthenticatedInit)
    (before after : Full (World := World) (S := S)) (handle : Nat) (inv : Invariant hmac before)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      ready.reference ∈ after.1.1.used ∧ Invariant hmac after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨view, middle⟩, called, continued⟩ := supported
  have mid := boundary_invariant hmac other boundary boundaryPreserves .view before (view, middle) inv called
  split_ifs at continued with consumed
  · simp at continued
  · rw [retain_program] at continued
    have result := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.client_retained hmac other preserves
      view.control authenticated middle after handle mid.1 mid.2.1 mid.2.2 continued
    obtain ⟨ready, stored, used, valid, trace, refs⟩ := result
    exact ⟨ready, stored, used, valid, trace, refs⟩


theorem afterAuthentication_retained (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.SessionsPreserved other)
    (boundaryPreserves : BoundaryPreserved boundary) (authenticated : registration.AuthenticatedInit)
    (before after : Full (World := World) (S := S)) (handle : Nat) (inv : Invariant hmac before)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      ready.reference ∈ after.1.1.used ∧ Invariant hmac after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨view, middle⟩, called, continued⟩ := supported
  have mid := boundary_invariant hmac other boundary boundaryPreserves .view before (view, middle) inv called
  split_ifs at continued with consumed
  · simp at continued
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_spec_query] at continued
    obtain ⟨⟨admitted, next⟩, called, rest⟩ := continued
    have nextInv := boundary_invariant hmac other boundary boundaryPreserves .reserve middle (admitted, next) mid called
    cases admitted with
    | false => simp at rest
    | true => exact begin_retained hmac other boundary preserves boundaryPreserves authenticated next after handle nextInv rest


theorem afterPin_retained (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.SessionsPreserved other)
    (boundaryPreserves : BoundaryPreserved boundary) (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before after : Full (World := World) (S := S)) (handle : Nat) (inv : Invariant hmac before)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      ready.reference ∈ after.1.1.used ∧ Invariant hmac after := by
  cases pin with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin] at supported
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin] at supported
  | ok optional =>
    cases optional with
    | none => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin] at supported
    | some key =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin, simulateQ_bind,
        StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
        simulateQ_spec_query] at supported
      obtain ⟨⟨checked, middle⟩, called, rest⟩ := supported
      have mid := boundary_invariant hmac other boundary boundaryPreserves (.authenticate key packet) before (checked, middle) inv called
      cases checked with
      | fail error => simp at rest
      | div => simp at rest
      | ok pair =>
        rcases pair with ⟨events, authentication⟩
        cases authentication with
        | Accepted authenticated => exact afterAuthentication_retained hmac other boundary preserves boundaryPreserves authenticated middle after handle mid rest
        | _ => simp at rest


theorem accept_retained (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.SessionsPreserved other)
    (boundaryPreserves : BoundaryPreserved boundary) (packet : registration.InitPacket)
    (before after : Full (World := World) (S := S)) (handle : Nat) (inv : Invariant hmac before)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept packet)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      ready.reference ∈ after.1.1.used ∧ Invariant hmac after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨pin, middle⟩, called, rest⟩ := supported
  have mid := boundary_invariant hmac other boundary boundaryPreserves .pin before (pin, middle) inv called
  exact afterPin_retained hmac other boundary preserves boundaryPreserves packet pin middle after handle mid rest

theorem typedAccept_retained (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.SessionsPreserved other)
    (boundaryPreserves : BoundaryPreserved boundary) (packet : registration.InitPacket)
    (before after : Full (World := World) (S := S)) (handle : Nat) (inv : Invariant hmac before)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      ready.reference ∈ after.1.1.used ∧ Invariant hmac after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨tickReply, middle⟩, called, rest⟩ := supported
  have mid := boundary_invariant hmac other boundary boundaryPreserves .tick before (tickReply, middle) inv called
  exact accept_retained hmac other boundary preserves boundaryPreserves packet middle after handle mid rest

/-- The complete beginning, including every refusal and failure, preserves private references. -/
theorem begin_invariant (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.SessionsPreserved other)
    (boundaryPreserves : BoundaryPreserved boundary) (authenticated : registration.AuthenticatedInit)
    (before : Full (World := World) (S := S)) (result : RustM (Option Nat) × Full (World := World) (S := S))
    (inv : Invariant hmac before)
    (supported : result ∈ support ((simulateQ (handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated)).run before)) : Invariant hmac result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨view, middle⟩, called, continued⟩ := supported
  have mid := boundary_invariant hmac other boundary boundaryPreserves .view before (view, middle) inv called
  split_ifs at continued with consumed
  · simp at continued
    cases continued
    exact mid
  · rw [retain_program] at continued
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.client_invariant hmac other preserves
      view.control authenticated middle result mid.1 mid.2.1 mid.2.2 continued


theorem afterAuthentication_invariant (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.SessionsPreserved other)
    (boundaryPreserves : BoundaryPreserved boundary) (authenticated : registration.AuthenticatedInit)
    (before : Full (World := World) (S := S)) (result : RustM (Option Nat) × Full (World := World) (S := S))
    (inv : Invariant hmac before)
    (supported : result ∈ support ((simulateQ (handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)).run before)) : Invariant hmac result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨view, middle⟩, called, continued⟩ := supported
  have mid := boundary_invariant hmac other boundary boundaryPreserves .view before (view, middle) inv called
  split_ifs at continued with consumed
  · simp at continued
    cases continued
    exact mid
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_spec_query] at continued
    obtain ⟨⟨admitted, next⟩, called, rest⟩ := continued
    have nextInv := boundary_invariant hmac other boundary boundaryPreserves .reserve middle (admitted, next) mid called
    cases admitted with
    | false =>
      simp at rest
      cases rest
      exact nextInv
    | true => exact begin_invariant hmac other boundary preserves boundaryPreserves authenticated next result nextInv rest


theorem afterPin_invariant (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.SessionsPreserved other)
    (boundaryPreserves : BoundaryPreserved boundary) (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before : Full (World := World) (S := S)) (result : RustM (Option Nat) × Full (World := World) (S := S))
    (inv : Invariant hmac before)
    (supported : result ∈ support ((simulateQ (handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)).run before)) : Invariant hmac result.2 := by
  cases pin with
  | fail error =>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin] at supported
    cases supported
    exact inv
  | div =>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin] at supported
    cases supported
    exact inv
  | ok optional =>
    cases optional with
    | none =>
      simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin] at supported
      cases supported
      exact inv
    | some key =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin, simulateQ_bind,
        StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
        simulateQ_spec_query] at supported
      obtain ⟨⟨checked, middle⟩, called, rest⟩ := supported
      have mid := boundary_invariant hmac other boundary boundaryPreserves (.authenticate key packet) before (checked, middle) inv called
      cases checked with
      | fail error => simp at rest; cases rest; exact mid
      | div => simp at rest; cases rest; exact mid
      | ok pair =>
        rcases pair with ⟨events, authentication⟩
        cases authentication with
        | Accepted authenticated => exact afterAuthentication_invariant hmac other boundary preserves boundaryPreserves authenticated middle result mid rest
        | _ => simp at rest; cases rest; exact mid


theorem accept_invariant (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.SessionsPreserved other)
    (boundaryPreserves : BoundaryPreserved boundary) (packet : registration.InitPacket)
    (before : Full (World := World) (S := S)) (result : RustM (Option Nat) × Full (World := World) (S := S))
    (inv : Invariant hmac before)
    (supported : result ∈ support ((simulateQ (handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept packet)).run before)) : Invariant hmac result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨pin, middle⟩, called, rest⟩ := supported
  have mid := boundary_invariant hmac other boundary boundaryPreserves .pin before (pin, middle) inv called
  exact afterPin_invariant hmac other boundary preserves boundaryPreserves packet pin middle result mid rest

/-- The actual typed Accept preserves private reference consistency on every supported result. -/
theorem typedAccept_invariant (hmac : HmacSha512)
    (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.SessionsPreserved other)
    (boundaryPreserves : BoundaryPreserved boundary) (packet : registration.InitPacket)
    (before : Full (World := World) (S := S)) (result : RustM (Option Nat) × Full (World := World) (S := S))
    (inv : Invariant hmac before)
    (supported : result ∈ support ((simulateQ (handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run before)) : Invariant hmac result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨tickReply, middle⟩, called, rest⟩ := supported
  have mid := boundary_invariant hmac other boundary boundaryPreserves .tick before (tickReply, middle) inv called
  exact accept_invariant hmac other boundary preserves boundaryPreserves packet middle result mid rest

#guard_full_output_values typedAccept_invariant includes [accept_invariant, boundary_invariant]
#guard_full_output_values begin_invariant includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.client_invariant, retain_program, boundary_invariant]
#guard_full_output_values typedAccept_retained includes [accept_retained, boundary_invariant]
#guard_full_output_values begin_retained includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.client_retained, retain_program, boundary_invariant]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.Invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.Invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.BoundaryPreserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.BoundaryPreserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.boundary_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.boundary_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.retain_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.retain_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.begin_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.begin_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.afterAuthentication_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.afterAuthentication_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.afterPin_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.afterPin_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.accept_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.accept_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.typedAccept_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.typedAccept_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.begin_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.begin_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.afterAuthentication_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.afterAuthentication_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.afterPin_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.afterPin_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.accept_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.accept_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.typedAccept_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.typedAccept_invariant
