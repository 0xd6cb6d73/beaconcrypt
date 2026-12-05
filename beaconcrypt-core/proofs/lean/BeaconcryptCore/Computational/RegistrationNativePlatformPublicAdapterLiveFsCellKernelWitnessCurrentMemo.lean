-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo
/-! The existing persistent Current interpreter satisfies the roster frames by construction. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent (Boundary Request)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver (Extra Full)
variable {World S : Type}

noncomputable def boundary (side : QueryImpl Boundary (StateT S ProbComp)) :
    QueryImpl Boundary (StateT (Extra (World := World) (S := S)) ProbComp)
  | .view => fun before => pure (⟨before.1.control, before.1.consumed⟩, before)
  | query => fun before => (fun actual => (actual.1, (before.1, actual.2))) <$> (side query).run before.2

theorem primitive_frame (other : QueryImpl Old (StateT S ProbComp)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.SessionsPreserved
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive (World := World) other) := by
  intro query before result called
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive, StateT.run,
    support_map, Set.mem_image] at called
  obtain ⟨actual, _, same⟩ := called
  cases same
  rfl

theorem boundary_frame (side : QueryImpl Boundary (StateT S ProbComp)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.BoundaryPreserved (boundary (World := World) side) := by
  intro query before result called
  cases query <;> simp only [boundary, StateT.run, support_map, Set.mem_image, mem_support_pure_iff] at called
  case view => cases called; rfl
  all_goals
    obtain ⟨actual, _, same⟩ := called
    cases same
    rfl

/-- Every typed Accept result under the existing reference-only persistent service preserves the memo, observations and retained references without a caller frame premise. -/
theorem typedAccept_invariant (hmac : HmacSha512)
    (other : QueryImpl Old (StateT S ProbComp)) (side : QueryImpl Boundary (StateT S ProbComp))
    (packet : registration.InitPacket) (before : Full (World := World) (S := S))
    (result : RustM (Option Nat) × Full (World := World) (S := S))
    (inv : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.Invariant hmac before)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive other) (boundary side))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.Invariant hmac result.2 :=
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.typedAccept_invariant hmac _ _
    (primitive_frame other) (boundary_frame side) packet before result inv supported


/-- Forget only the internal occurrence trace, retaining the complete persistent source state. -/
def project (before : Full (World := World) (S := S)) : RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.State World S :=
  (before.1.1, before.2)

theorem query_forget (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (side : QueryImpl Boundary (StateT S ProbComp))
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : Full (World := World) (S := S)) :
    Prod.map id project <$> (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive other) (boundary side) query).run before =
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler hmac other side query).run (project before) := by
  cases query with
  | inl query =>
    cases query with
    | inl selected =>
      exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.query_forget hmac
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive other) selected before
    | inr ready =>
      simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler,
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.handler,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.handler,
        StateT.run, Functor.map_map, Prod.map_def, project]
  | inr query =>
    cases query <;> simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler,
      boundary, StateT.run, Functor.map_map, Prod.map_def, project]

/-- Arbitrary adaptive Current programs agree exactly after erasing the private occurrence trace. -/
theorem program_forget (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (side : QueryImpl Boundary (StateT S ProbComp)) {Value : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec Value)
    (before : Full (World := World) (S := S)) :
    Prod.map id project <$> (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive other) (boundary side)) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrentMemo.handler hmac other side) work).run (project before) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ project _ work before
  intro query current
  exact query_forget hmac other side query current


/-- A successful typed Accept in this same interpreter stores a reference already recorded by its private root callback. -/
theorem typedAccept_retained (hmac : HmacSha512)
    (other : QueryImpl Old (StateT S ProbComp)) (side : QueryImpl Boundary (StateT S ProbComp))
    (packet : registration.InitPacket) (before after : Full (World := World) (S := S)) (handle : Nat)
    (inv : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.Invariant hmac before)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.primitive other) (boundary side))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      ready.reference ∈ after.1.1.used ∧ RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.Invariant hmac after :=
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.typedAccept_retained hmac _ _
    (primitive_frame other) (boundary_frame side) packet before after handle inv supported

#guard_full_output_values program_forget includes [query_forget]
#guard_full_output_values typedAccept_retained includes [primitive_frame, boundary_frame, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.typedAccept_retained]
#guard_full_output_values typedAccept_invariant includes [primitive_frame, boundary_frame, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.typedAccept_invariant]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.boundary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.primitive_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.primitive_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.boundary_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.boundary_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.typedAccept_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.typedAccept_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.query_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.query_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.program_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.program_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.typedAccept_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo.typedAccept_retained
