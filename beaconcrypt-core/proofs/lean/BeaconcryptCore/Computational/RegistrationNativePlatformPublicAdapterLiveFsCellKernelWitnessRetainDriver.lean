-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverSuffix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore
/-! The actual reference-only Server driver shares one root memo, occurrence trace and one-use token store. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain (Spec)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace (Store)
variable {World S Value : Type}

abbrev Extra := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World × S
abbrev Full := Store (S := Extra (World := World) (S := S))

/-- The driver uses the same private memo and trace; retention stores only the opaque Server reference. -/
noncomputable def handler (hmac : HmacSha512) (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp)) :
    QueryImpl Spec (StateT (Full (World := World) (S := S)) ProbComp)
  | .inl query => RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other query
  | .inr ready => fun before =>
      (fun result => (result.1, (before.1, (result.2, before.2.2)))) <$>
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run before.2.1

/-- Lifting the driver's actual AST through the outer retain interface does not change any source operation or state. -/
theorem driver_program (hmac : HmacSha512) (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value) :
    simulateQ (handler hmac other) (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift work) =
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query before
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift, simulateQ_spec_query, handler]

/-- The ordinary agreement service may update its world and auxiliary state, but not the one-use session roster. -/
def SessionsPreserved (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp)) : Prop :=
  ∀ query before result, result ∈ support ((other query).run before) → result.2.1.sessions = before.1.sessions

/-- Every actual driver query preserves the roster when its non-root backend does. -/
theorem driver_query_sessions (hmac : HmacSha512) (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : SessionsPreserved other) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : Full (World := World) (S := S)) (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query × Full (World := World) (S := S))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other query).run before)) :
    result.2.2.1.sessions = before.2.1.sessions := by
  cases query with
  | inl selected =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, _called, same⟩ := supported
    cases same
    rfl
  | inr query =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact preserves query before.2 actual called

/-- The complete adaptive agreement driver cannot change token handles while executing its ordinary world callbacks. -/
theorem driver_sessions (hmac : HmacSha512) (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : SessionsPreserved other) (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : Full (World := World) (S := S)) (result : Value × Full (World := World) (S := S))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other) work).run before)) :
    result.2.2.1.sessions = before.2.1.sessions := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other)
    (fun current => current.2.1.sessions = before.2.1.sessions)
    (fun query current prior reached called => (driver_query_sessions hmac other preserves query current reached called).trans prior)
    work before rfl result supported

/-- The actual driver preserves existing live-token references while recording any new root callbacks. -/
theorem driver_referenced (hmac : HmacSha512) (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : SessionsPreserved other) (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : Full (World := World) (S := S)) (result : Value × Full (World := World) (S := S))
    (valid : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid hmac before.1.1)
    (used : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Used before.1.1 before.1.2)
    (references : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced before.1.1 before.2.1)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other) work).run before)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid hmac result.2.1.1 ∧
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Used result.2.1.1 result.2.1.2 ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced result.2.1.1 result.2.2.1 := by
  have kept := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverSuffix.program_keeps hmac other work before result valid used supported
  have sessions := driver_sessions hmac other preserves work before result supported
  refine ⟨kept.1, kept.2.1, ?_⟩
  intro ready present
  rw [sessions] at present
  exact (kept.2.2.2 ready.reference (references ready present)).1

/-- A successful actual reference-only Server client retains a memo-recorded token at its returned handle. -/
theorem client_retained (hmac : HmacSha512) (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : SessionsPreserved other) (control : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (before after : Full (World := World) (S := S)) (handle : Nat)
    (valid : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid hmac before.1.1)
    (used : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Used before.1.1 before.1.2)
    (references : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced before.1.1 before.2.1)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control .Fresh authenticated)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      ready.reference ∈ after.1.1.used ∧ RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid hmac after.1.1 ∧
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Used after.1.1 after.1.2 ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced after.1.1 after.2.1 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client, simulateQ_bind,
    driver_program, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨result, middle⟩, called, continued⟩ := supported
  have inv := driver_referenced hmac other preserves (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control .Fresh authenticated)
    before (result, middle) valid used references called
  have rooted := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.admission_rooted hmac other 9
    (agreement.begin_server_agreement control .Fresh authenticated) RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial
    before (result, middle) valid used called
  cases result with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at continued
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at continued
  | ok outcome =>
    cases outcome with
    | native frame => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at continued
    | completed word completion =>
      cases completion with
      | rejected reason => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at continued
      | beacon ready => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at continued
      | server ready =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.OutcomeRooted,
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.Rooted] at rooted
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish, simulateQ_spec_query,
          handler, StateT.run, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained] at continued
        cases retained : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready middle.2.1 with
        | fail error => simp [retained] at continued
        | div => simp [retained] at continued
        | ok value =>
          rcases value with ⟨reply, nextStore⟩
          cases reply with
          | none => simp [retained] at continued
          | some allocated =>
            simp only [retained, map_pure, mem_support_pure_iff, Prod.mk.injEq, RustM.ok.injEq, Option.some.injEq] at continued
            obtain ⟨sameHandle, sameState⟩ := continued
            subst allocated
            subst after
            have stored := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference ready middle.2.1 nextStore handle retained
            have keep := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.retain middle.1.1 ready middle.2.1
              (.ok (some handle, nextStore)) inv.2.2 rooted.1 retained
            exact ⟨ready, stored.2, rooted.1, inv.1, inv.2.1, keep⟩

/-- Every refusal, failure and successful retention preserves the private root and token invariants. -/
theorem client_invariant (hmac : HmacSha512) (other : QueryImpl Old (StateT (Extra (World := World) (S := S)) ProbComp))
    (preserves : SessionsPreserved other) (control : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (before : Full (World := World) (S := S)) (result : RustM (Option Nat) × Full (World := World) (S := S))
    (valid : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid hmac before.1.1)
    (used : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Used before.1.1 before.1.2)
    (references : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced before.1.1 before.2.1)
    (supported : result ∈ support ((simulateQ (handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control .Fresh authenticated)).run before)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid hmac result.2.1.1 ∧
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Used result.2.1.1 result.2.1.2 ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced result.2.1.1 result.2.2.1 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client, simulateQ_bind,
    driver_program, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨completion, middle⟩, called, continued⟩ := supported
  have inv := driver_referenced hmac other preserves (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control .Fresh authenticated)
    before (completion, middle) valid used references called
  have rooted := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.admission_rooted hmac other 9
    (agreement.begin_server_agreement control .Fresh authenticated) RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial
    before (completion, middle) valid used called
  cases completion with
  | fail error =>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at continued
    cases continued
    exact inv
  | div =>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at continued
    cases continued
    exact inv
  | ok outcome =>
    cases outcome with
    | native frame =>
      simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at continued
      cases continued
      exact inv
    | completed word completion =>
      cases completion with
      | rejected reason =>
        simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at continued
        cases continued
        exact inv
      | beacon ready =>
        simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] at continued
        cases continued
        exact inv
      | server ready =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.OutcomeRooted,
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.Rooted] at rooted
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish, simulateQ_spec_query,
          handler, StateT.run, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained] at continued
        cases retained : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready middle.2.1 with
        | fail error =>
          simp [retained] at continued
          cases continued
          exact inv
        | div =>
          simp [retained] at continued
          cases continued
          exact inv
        | ok value =>
          rcases value with ⟨reply, nextStore⟩
          simp only [retained, map_pure, mem_support_pure_iff] at continued
          cases continued
          exact ⟨inv.1, inv.2.1, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.retain
            middle.1.1 ready middle.2.1 (.ok (reply, nextStore)) inv.2.2 rooted.1 retained⟩

#guard_full_output_values client_invariant includes [driver_referenced, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.admission_rooted, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.retain]
#guard_full_output_values driver_referenced includes [driver_sessions, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverSuffix.program_keeps]

#guard_full_output_values driver_sessions includes [driver_query_sessions]
#guard_full_output_values client_retained includes [driver_referenced, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.admission_rooted, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.retain]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.driver_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.driver_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.SessionsPreserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.SessionsPreserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.driver_query_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.driver_query_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.driver_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.driver_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.driver_referenced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.driver_referenced

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.client_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.client_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.client_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.client_invariant
