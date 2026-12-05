-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootKey
/-! A joint private trace records the actual root request, pre-call native/provider state and exact real Extract/Expand receipt. The word trace keeps the original descriptor before clearing. Evaluation projects that trace directly to source requests; no relation is inferred from equal returned roots or tokens. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace
open PqxdhKemIndCca
open PqxdhSecretInputKdf
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider (evalQuery evalReply)
variable {I KemSK T : Type} {base : OracleSpec I}
abbrev WordBase := RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.State (T := T) (KemSK := KemSK)
abbrev ActualBase := RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.ActualState (T := T) (KemSK := KemSK)

structure WordRead (T KemSK : Type) where
  before : WordBase (T := T) (KemSK := KemSK)
  original : agreement.RootKdfRequest
  word : Word
  reply : core.option.Option (Array Std.U8 32#usize)

structure ActualRead (T KemSK : Type) where
  before : ActualBase (T := T) (KemSK := KemSK)
  read : RegistrationNativePlatformPublicAdapterArchivalRootService.Read
  reply : core.option.Option (Array Std.U8 32#usize)

abbrev State := T × (RegistrationNativeSecretWordKemProvider.State KemSK × List (WordRead T KemSK))
abbrev ActualState := T × ((PqxdhLiveKemBirth.Pool KemSK × RegistrationNativeKemSwitchSource.Phase) × List (ActualRead T KemSK))

def evaluateRead (hmac : HmacSha512) (candidate : MlKemSharedSecret) (entry : WordRead T KemSK) : ActualRead T KemSK :=
  let request := RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request entry.original entry.word candidate
  let prk := extract hmac (absBytes request.input)
  ⟨RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate entry.before,
    ⟨request, prk, expandRoot hmac prk⟩, entry.reply⟩

def project (hmac : HmacSha512) (candidate : MlKemSharedSecret) (before : State (T := T) (KemSK := KemSK)) : ActualState (T := T) (KemSK := KemSK) :=
  (before.1, (RegistrationNativeSecretWordKemProvider.evalState candidate before.2.1,
    before.2.2.map (evaluateRead hmac candidate)))

def actualTrace (hmac : HmacSha512) (before : ActualBase (T := T) (KemSK := KemSK))
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK).Range query →
      List (ActualRead T KemSK) → List (ActualRead T KemSK) :=
  match query with
  | .inl _ => fun _ past => past
  | .inr request => fun reply past =>
      if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then
        let prk := extract hmac (absBytes request.input)
        past ++ [⟨before, ⟨request, prk, expandRoot hmac prk⟩, reply⟩]
      else past

def wordTrace (before : WordBase (T := T) (KemSK := KemSK))
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query →
      List (WordRead T KemSK) → List (WordRead T KemSK) :=
  match query with
  | .inl _ => fun _ past => past
  | .inr selected => fun reply past =>
      if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed selected.1 then
        past ++ [⟨before, selected.1, selected.2, reply⟩]
      else past

noncomputable def actual (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK)
      (StateT (ActualState (T := T) (KemSK := KemSK)) ProbComp) := fun query before =>
  (fun result => (result.1, (result.2.1, (result.2.2,
    actualTrace setup.hmac (before.1, before.2.1) query result.1 before.2.2)))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual setup other selected pairs publicKey challenge candidate query).run (before.1, before.2.1)

noncomputable def symbolic (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK)
      (StateT (State (T := T) (KemSK := KemSK)) ProbComp) := fun query before =>
  (fun result => (result.1, (result.2.1, (result.2.2,
    wordTrace (before.1, before.2.1) query result.1 before.2.2)))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic setup other selected pairs publicKey challenge candidate query).run (before.1, before.2.1)

/-- The private trace projects the exact reached source request and pre-call provider state, rather than reconstructing input from a cleared result. -/
theorem trace_project (hmac : HmacSha512) (candidate : MlKemSharedSecret)
    (before : WordBase (T := T) (KemSK := KemSK))
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (reply : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query)
    (past : List (WordRead T KemSK)) :
    (wordTrace before query reply past).map (evaluateRead hmac candidate) =
      actualTrace hmac (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project candidate before)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.evalQuery candidate query)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.evalReply candidate query reply)
        (past.map (evaluateRead hmac candidate)) := by
  rcases query with query | ⟨request, word⟩
  · rfl
  · by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
    all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed] at fixed
    all_goals simp [wordTrace, actualTrace, RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.evalQuery,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.evalReply, evaluateRead,
      RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request,
      RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed, fixed]

/-- The concrete early provider and private root trace jointly preserve each actual query, its original pre-call state, exact reply and real Extract/Expand receipt. -/
theorem query_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State (T := T) (KemSK := KemSK)) :
    (fun result => (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.evalReply candidate query result.1,
      project setup.hmac candidate result.2)) <$>
      (symbolic setup other selected pairs publicKey challenge candidate query).run before =
      (actual setup other selected pairs publicKey challenge candidate
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.evalQuery candidate query)).run
          (project setup.hmac candidate before) := by
  rcases before with ⟨native, early, past⟩
  simp only [actual, symbolic, StateT.run, project, Functor.map_map]
  have same := RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.query_source
    setup other selected pairs publicKey challenge candidate query (native, early)
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project, StateT.run] at same
  rw [← same, Functor.map_map]
  congr 1
  funext result
  rcases result with ⟨reply, nativeAfter, earlyAfter⟩
  rw [trace_project]
  rfl

private theorem server_encapsulate (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (key : core.option.Option (Array Std.U8 1184#usize)) (word : Word) (before : State (T := T) (KemSK := KemSK)) :
    (fun result => (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalReply candidate (.encapsulate key, word) result.1,
      project setup.hmac candidate result.2)) <$> (simulateQ (symbolic setup other selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks (.encapsulate key, word))).run before =
      (simulateQ (actual setup other selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer checks (.encapsulate key))).run (project setup.hmac candidate before) := by
  cases key with
  | none => rfl
  | some key =>
    by_cases admitted : checks.kemKey (RegistrationRootInput.pqKey key) = true
    · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer, RegistrationNativeKemInterface.server,
        admitted, ite_true, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate,
        RegistrationNativeKemInterface.encapsulate, simulateQ_map, simulateQ_spec_query, StateT.run_map,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old, Functor.map_map]
      have same := query_source setup other selected pairs publicKey challenge candidate (.inl (.inr (.inr (RegistrationRootInput.pqKey key)))) before
      dsimp only [evalQuery, evalReply] at same
      rw [← same, Functor.map_map]
      congr 1
    · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer, RegistrationNativeKemInterface.server,
        admitted]
      rfl


/-- The concrete early ordinary-KEM provider instantiates the operational Server driver coupling while retaining its complete native ambient and private pool/transcript state. -/
theorem server_coupled (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.QueryCoupling candidate (project setup.hmac candidate)
      (actual setup other selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer checks)
      (symbolic setup other selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks) := by
  rintro ⟨query, word⟩ before
  cases query with
  | encapsulate key => exact server_encapsulate setup other selected pairs publicKey challenge candidate checks key word before
  | decapsulate ciphertext => rfl
  | root request => exact query_source setup other selected pairs publicKey challenge candidate (.inr (request, word)) before
  | convertPublic key | convertSecret role | generate role | dh request =>
    simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer, RegistrationNativeKemInterface.server,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other,
      RegistrationNativeKemInterface.other, simulateQ_spec_query, symbolic, actual, project, wordTrace, actualTrace,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual, StateT.run,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalQuery,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalReply, Functor.map_map, id_eq]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.trace_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.trace_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.server_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.server_coupled

/-- A reached real root appends exactly its original request, pre-call state and genuine source Extract/Expand receipt; the returned root is the same receipt root under the existing functional source equation. -/
theorem root_read (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : SourceRootCorrect setup.source setup.hmac) (request : agreement.RootKdfRequest)
    (fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request)
    (before : ActualBase (T := T) (KemSK := KemSK)) (past : List (ActualRead T KemSK)) :
    ∃ entry, actualTrace setup.hmac before (.inr request)
      (.Some (RegistrationAgreementShared.rootResponse setup.source.crypto request)) past = past ++ [entry] ∧
      entry.before = before ∧ entry.read.request = request ∧
      RegistrationNativePlatformPublicAdapterArchivalRootService.SourceReceipt setup.source request entry.read ∧
      entry.reply = .Some (PqxdhRootTableInitialization.rootArray entry.read.root) := by
  let prk := extract setup.hmac (absBytes request.input)
  let read : RegistrationNativePlatformPublicAdapterArchivalRootService.Read := ⟨request, prk, expandRoot setup.hmac prk⟩
  refine ⟨⟨before, read, .Some (RegistrationAgreementShared.rootResponse setup.source.crypto request)⟩, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [actualTrace, fixed, ite_true]
    rfl
  · exact ⟨rfl, RegistrationNativePlatformPublicAdapterArchivalRootService.root_source setup.source setup.hmac correct request fixed⟩
  · rw [RegistrationNativePlatformPublicAdapterArchivalRootService.root_source setup.source setup.hmac correct request fixed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.root_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.root_read

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace
