-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentMemo
/-! A completed reference callback records the exact private occurrence, not a value-based match. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativeSecretWord (Word Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (State)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace (Trace)

/-- A present root callback is admitted, hence it appends its exact request/word reference to the private trace. -/
theorem callback_occurrence (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word)
    (before : State × Trace) (result : Option Key × (State × Trace)) (key : Key)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler hmac request word).run before))
    (present : result.1 = some key) :
    key = RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word ∧ some key ∈ result.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler, StateT.run,
    support_map, Set.mem_image] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · have fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request := admitted.2
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback,
      StateT.run, admitted, ↓reduceIte, support_map, Set.mem_image] at called
    obtain ⟨draw, _, same⟩ := called
    cases same
    simp only [Option.some.injEq] at present
    subst key
    simp [fixed]
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback,
      admitted, ↓reduceIte, mem_support_pure_iff] at called
    cases called
    cases present


/-- The successful reference is appended at this callback, even if an equal reference was seen earlier. -/
theorem callback_append (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word)
    (before : State × Trace) (result : Option Key × (State × Trace)) (key : Key)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler hmac request word).run before))
    (present : result.1 = some key) : result.2.2 = before.2 ++ [some key] := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler, StateT.run,
    support_map, Set.mem_image] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · have fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request := admitted.2
    simpa [fixed] using congrArg (fun value => before.2 ++ [value]) present
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback,
      admitted, ↓reduceIte, mem_support_pure_iff] at called
    cases called
    cases present

/-- A successful reached Server root leaf records the very reference retained by its completion. -/
theorem root_leaf_occurrence {S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (fuel : Nat) (pending : agreement.RootKdfPending) (word outputWord : Word)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.Store (S := S))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : (.ok (.completed outputWord (.server ready)), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive (fuel + 1) ⟨.RootKdf pending, word⟩)).run before)) :
    some ready.reference ∈ after.1.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program, simulateQ_map,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift,
    simulateQ_spec_query, StateT.run_map, Functor.map_map] at supported
  simp only [support_map, Set.mem_image] at supported
  obtain ⟨⟨present, state⟩, called, same⟩ := supported
  obtain ⟨outEq, stateEq⟩ := Prod.mk.inj same
  subst after
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler, StateT.run,
    support_map, Set.mem_image] at called
  obtain ⟨actual, rootCall, eq⟩ := called
  cases eq
  cases reply : actual.1 with
  | none =>
    simp [reply, RegistrationNativePlatformPublicAdapterArchivalRootReference.resume] at outEq
    cases candidate : (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero).candidate <;> simp [candidate] at outEq
  | some key =>
    have occurrence := callback_occurrence hmac _ word before.1 actual key rootCall reply
    simp only [reply, Option.isSome_some] at outEq
    unfold RegistrationNativePlatformPublicAdapterArchivalRootReference.resume at outEq
    cases candidate : (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero).candidate <;> simp [candidate] at outEq
    rw [← outEq.2]
    simpa [RegistrationNativePlatformPublicAdapterArchivalRootReference.key, ← occurrence.1] using occurrence.2


theorem root_leaf_append {S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (fuel : Nat) (pending : agreement.RootKdfPending) (word outputWord : Word)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.Store (S := S))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : (.ok (.completed outputWord (.server ready)), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive (fuel + 1) ⟨.RootKdf pending, word⟩)).run before)) :
    after.1.2 = before.1.2 ++ [some ready.reference] := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program, simulateQ_map,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift,
    simulateQ_spec_query, StateT.run_map, Functor.map_map] at supported
  simp only [support_map, Set.mem_image] at supported
  obtain ⟨⟨present, state⟩, called, same⟩ := supported
  obtain ⟨outEq, stateEq⟩ := Prod.mk.inj same
  subst after
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler, StateT.run,
    support_map, Set.mem_image] at called
  obtain ⟨actual, rootCall, eq⟩ := called
  cases eq
  cases reply : actual.1 with
  | none =>
    simp [reply, RegistrationNativePlatformPublicAdapterArchivalRootReference.resume] at outEq
    cases candidate : (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero).candidate <;> simp [candidate] at outEq
  | some key =>
    have occurrence := callback_occurrence hmac _ word before.1 actual key rootCall reply
    have appended := callback_append hmac _ word before.1 actual key rootCall reply
    simp only [reply, Option.isSome_some] at outEq
    unfold RegistrationNativePlatformPublicAdapterArchivalRootReference.resume at outEq
    cases candidate : (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero).candidate <;> simp [candidate] at outEq
    rw [← outEq.2]
    simpa [RegistrationNativePlatformPublicAdapterArchivalRootReference.key, ← occurrence.1] using appended



theorem driver_query_prefix {S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.Store (S := S))
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.Store (S := S))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other query).run before)) :
    before.1.2 <+: result.2.1.2 := by
  cases query with
  | inl selected =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler, StateT.run, support_map, Set.mem_image] at called
    obtain ⟨rootResult, _, same⟩ := called
    cases same
    split <;> simp
  | inr query =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨actual, _, same⟩ := supported
    cases same
    exact List.prefix_refl _

theorem driver_program_prefix {S Value : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.Store (S := S))
    (result : Value × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.Store (S := S))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other) work).run before)) :
    before.1.2 <+: result.2.1.2 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other)
    (fun current => before.1.2 <+: current.1.2)
    (fun query current prior reached called => prior.trans (driver_query_prefix hmac other query current reached called))
    work before (List.prefix_refl _) result supported

/-- Any supported successful Server completion in the actual bounded agreement driver has its own callback occurrence in the final trace. -/
theorem drive_occurrence {S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.Store (S := S))
    (word : Word) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : (.ok (.completed word (.server ready)), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before)) :
    some ready.reference ∈ after.1.2 := by
  induction fuel generalizing frame before with
  | zero =>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive] at supported
  | succ fuel ih =>
    rcases frame with ⟨phase, originalWord⟩
    cases phase
    case RootKdf pending => exact root_leaf_occurrence hmac other fuel pending originalWord word before after ready supported
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨reply, middle⟩, _called, rest⟩ := supported
      cases reply with
      | ok next => exact ih next middle rest
      | fail error => simp at rest
      | div => simp at rest


/-- A successful Server agreement appends its own callback occurrence after the incoming trace. -/
theorem drive_new_occurrence {S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.Store (S := S))
    (word : Word) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : (.ok (.completed word (.server ready)), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before)) :
    ∃ earlierEntries, after.1.2 = before.1.2 ++ earlierEntries ++ [some ready.reference] := by
  induction fuel generalizing frame before with
  | zero => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive] at supported
  | succ fuel ih =>
    rcases frame with ⟨phase, originalWord⟩
    cases phase
    case RootKdf pending =>
      refine ⟨[], ?_⟩
      simpa using root_leaf_append hmac other fuel pending originalWord word before after ready supported
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨reply, middle⟩, called, rest⟩ := supported
      cases reply with
      | ok next =>
        obtain ⟨suffix, same⟩ := ih next middle rest
        have preservedPrefix := driver_program_prefix hmac other _ before (RustM.ok next, middle) called
        obtain ⟨earlier, earlierEq⟩ := preservedPrefix
        refine ⟨earlier ++ suffix, ?_⟩
        rw [same, ← earlierEq]
        simp only [List.append_assoc]
      | fail error => simp at rest
      | div => simp at rest

theorem admission_occurrence {S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (fuel : Nat) (entry : RustM agreement.AgreementEffect) (initialWord word : Word)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.Store (S := S))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : (.ok (.completed word (.server ready)), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel entry initialWord)).run before)) :
    some ready.reference ∈ after.1.2 := by
  cases entry with
  | ok phase => exact drive_occurrence hmac other fuel ⟨phase, initialWord⟩ before after word ready supported
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission] at supported
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission] at supported


theorem admission_new_occurrence {S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (StateT S ProbComp))
    (fuel : Nat) (entry : RustM agreement.AgreementEffect) (initialWord word : Word)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.Store (S := S))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : (.ok (.completed word (.server ready)), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDriverTrace.handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel entry initialWord)).run before)) :
    ∃ earlierEntries, after.1.2 = before.1.2 ++ earlierEntries ++ [some ready.reference] := by
  cases entry with
  | ok phase => exact drive_new_occurrence hmac other fuel ⟨phase, initialWord⟩ before after word ready supported
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission] at supported
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission] at supported


/-- The actual successful Server retain operation stores the same reference as its own newly observed root callback. -/
theorem client_occurrence {World S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (control : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full (World := World) (S := S))
    (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control .Fresh authenticated)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      some ready.reference ∈ after.1.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client, simulateQ_bind,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.driver_program,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨result, middle⟩, called, continued⟩ := supported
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
        have occurrence := admission_occurrence hmac other 9 (agreement.begin_server_agreement control .Fresh authenticated)
          RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial word before middle ready called
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish, simulateQ_spec_query,
          RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.handler, StateT.run,
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained] at continued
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
            exact ⟨ready, (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference
              ready middle.2.1 nextStore handle retained).2, occurrence⟩


theorem client_new_occurrence {World S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (control : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full (World := World) (S := S))
    (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control .Fresh authenticated)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      ∃ earlierEntries, after.1.2 = before.1.2 ++ earlierEntries ++ [some ready.reference] := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client, simulateQ_bind,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.driver_program,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨result, middle⟩, called, continued⟩ := supported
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
        have occurrence := admission_new_occurrence hmac other 9 (agreement.begin_server_agreement control .Fresh authenticated)
          RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial word before middle ready called
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish, simulateQ_spec_query,
          RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.handler, StateT.run,
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained] at continued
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
            exact ⟨ready, (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference
              ready middle.2.1 nextStore handle retained).2, occurrence⟩


theorem boundary_trace {World S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full (World := World) (S := S))
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full (World := World) (S := S))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac other boundary (.inr query)).run before)) :
    result.2.1.2 = before.1.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler, StateT.run,
    support_map, Set.mem_image] at supported
  obtain ⟨actual, _, same⟩ := supported
  cases same
  rfl

theorem begin_occurrence {World S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (authenticated : registration.AuthenticatedInit)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full (World := World) (S := S)) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      some ready.reference ∈ after.1.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨view, middle⟩, _, continued⟩ := supported
  split_ifs at continued
  · simp at continued
  · rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.retain_program] at continued
    exact client_occurrence hmac other view.control authenticated middle after handle continued

theorem afterAuthentication_occurrence {World S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (authenticated : registration.AuthenticatedInit)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full (World := World) (S := S)) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      some ready.reference ∈ after.1.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨view, middle⟩, _, continued⟩ := supported
  split_ifs at continued
  · simp at continued
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_spec_query] at continued
    obtain ⟨⟨admitted, next⟩, _, rest⟩ := continued
    cases admitted with
    | false => simp at rest
    | true => exact begin_occurrence hmac other boundary authenticated next after handle rest


theorem afterPin_occurrence {World S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full (World := World) (S := S)) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      some ready.reference ∈ after.1.2 := by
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
      obtain ⟨⟨checked, middle⟩, _, rest⟩ := supported
      cases checked with
      | fail error => simp at rest
      | div => simp at rest
      | ok pair =>
        rcases pair with ⟨events, authentication⟩
        cases authentication with
        | Accepted authenticated => exact afterAuthentication_occurrence hmac other boundary authenticated middle after handle rest
        | _ => simp at rest

theorem accept_occurrence {World S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (packet : registration.InitPacket)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full (World := World) (S := S)) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept packet)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      some ready.reference ∈ after.1.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨pin, middle⟩, _, rest⟩ := supported
  exact afterPin_occurrence hmac other boundary packet pin middle after handle rest

/-- The actual successful typed Accept retains the very root reference in its own chronological private callback trace. -/
theorem typedAccept_occurrence {World S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (packet : registration.InitPacket)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full (World := World) (S := S)) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      some ready.reference ∈ after.1.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨tickReply, middle⟩, _, rest⟩ := supported
  exact accept_occurrence hmac other boundary packet middle after handle rest

theorem begin_new_occurrence {World S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (authenticated : registration.AuthenticatedInit)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full (World := World) (S := S)) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      ∃ earlierEntries, after.1.2 = before.1.2 ++ earlierEntries ++ [some ready.reference] := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨view, middle⟩, called, continued⟩ := supported
  have trace := boundary_trace hmac other boundary .view before (view, middle) called
  change middle.1.2 = before.1.2 at trace
  split_ifs at continued
  · simp at continued
  · rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.retain_program] at continued
    obtain ⟨ready, stored, entries, equation⟩ := client_new_occurrence hmac other view.control authenticated middle after handle continued
    exact ⟨ready, stored, entries, by simpa [trace] using equation⟩

theorem afterAuthentication_new_occurrence {World S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (authenticated : registration.AuthenticatedInit)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full (World := World) (S := S)) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      ∃ earlierEntries, after.1.2 = before.1.2 ++ earlierEntries ++ [some ready.reference] := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨view, middle⟩, called, continued⟩ := supported
  have trace := boundary_trace hmac other boundary .view before (view, middle) called
  change middle.1.2 = before.1.2 at trace
  split_ifs at continued
  · simp at continued
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_spec_query] at continued
    obtain ⟨⟨admitted, next⟩, calledReserve, rest⟩ := continued
    have traceNext := boundary_trace hmac other boundary .reserve middle (admitted, next) calledReserve
    change next.1.2 = middle.1.2 at traceNext
    cases admitted with
    | false => simp at rest
    | true =>
      obtain ⟨ready, stored, entries, equation⟩ := begin_new_occurrence hmac other boundary authenticated next after handle rest
      exact ⟨ready, stored, entries, by simpa [traceNext, trace] using equation⟩


theorem afterPin_new_occurrence {World S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full (World := World) (S := S)) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      ∃ earlierEntries, after.1.2 = before.1.2 ++ earlierEntries ++ [some ready.reference] := by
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
      have trace := boundary_trace hmac other boundary (.authenticate key packet) before (checked, middle) called
      change middle.1.2 = before.1.2 at trace
      cases checked with
      | fail error => simp at rest
      | div => simp at rest
      | ok pair =>
        rcases pair with ⟨events, authentication⟩
        cases authentication with
        | Accepted authenticated =>
          obtain ⟨ready, stored, entries, equation⟩ := afterAuthentication_new_occurrence hmac other boundary authenticated middle after handle rest
          exact ⟨ready, stored, entries, by simpa [trace] using equation⟩
        | _ => simp at rest

theorem accept_new_occurrence {World S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (packet : registration.InitPacket)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full (World := World) (S := S)) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept packet)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      ∃ earlierEntries, after.1.2 = before.1.2 ++ earlierEntries ++ [some ready.reference] := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨pin, middle⟩, called, rest⟩ := supported
  have trace := boundary_trace hmac other boundary .pin before (pin, middle) called
  change middle.1.2 = before.1.2 at trace
  obtain ⟨ready, stored, entries, equation⟩ := afterPin_new_occurrence hmac other boundary packet pin middle after handle rest
  exact ⟨ready, stored, entries, by simpa [trace] using equation⟩

/-- The actual successful typed Accept retains the very root reference in its own chronological private callback trace. -/
theorem typedAccept_new_occurrence {World S : Type} (hmac : HmacSha512)
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (boundary : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Extra (World := World) (S := S)) ProbComp))
    (packet : registration.InitPacket)
    (before after : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRetainDriver.Full (World := World) (S := S)) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrent.handler hmac other boundary)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run before)) :
    ∃ ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference after.2.1 handle = some ready.reference ∧
      ∃ earlierEntries, after.1.2 = before.1.2 ++ earlierEntries ++ [some ready.reference] := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query] at supported
  obtain ⟨⟨tickReply, middle⟩, called, rest⟩ := supported
  have trace := boundary_trace hmac other boundary .tick before (tickReply, middle) called
  change middle.1.2 = before.1.2 at trace
  obtain ⟨ready, stored, entries, equation⟩ := accept_new_occurrence hmac other boundary packet middle after handle rest
  exact ⟨ready, stored, entries, by simpa [trace] using equation⟩

#guard_full_output_values typedAccept_new_occurrence includes [accept_new_occurrence, boundary_trace]
#guard_full_output_values client_new_occurrence includes [admission_new_occurrence, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference]
#guard_full_output_values drive_new_occurrence includes [root_leaf_append, driver_program_prefix]
#guard_full_output_values root_leaf_append includes [callback_append, callback_occurrence]
#guard_full_output_values typedAccept_occurrence includes [accept_occurrence]
#guard_full_output_values client_occurrence includes [admission_occurrence, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference]
#guard_full_output_values drive_occurrence includes [root_leaf_occurrence]
#guard_full_output_values root_leaf_occurrence includes [callback_occurrence]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.callback_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.callback_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.root_leaf_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.root_leaf_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.drive_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.drive_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.admission_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.admission_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.client_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.client_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.begin_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.begin_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.afterAuthentication_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.afterAuthentication_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.afterPin_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.afterPin_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.accept_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.accept_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.typedAccept_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.typedAccept_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.callback_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.callback_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.root_leaf_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.root_leaf_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.driver_query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.driver_query_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.driver_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.driver_program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.drive_new_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.drive_new_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.admission_new_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.admission_new_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.client_new_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.client_new_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.boundary_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.boundary_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.begin_new_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.begin_new_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.afterAuthentication_new_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.afterAuthentication_new_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.afterPin_new_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.afterPin_new_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.accept_new_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.accept_new_occurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.typedAccept_new_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessCurrentOccurrence.typedAccept_new_occurrence
