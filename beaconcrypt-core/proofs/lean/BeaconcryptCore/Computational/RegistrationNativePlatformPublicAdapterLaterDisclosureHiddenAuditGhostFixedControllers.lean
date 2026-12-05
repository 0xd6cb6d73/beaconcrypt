-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditWorldMaterialize
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditFixedBuild

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! The fixed-table material relation carries the actual Ghost notes at their original entering-state cuts. No failed early Finish note is removed or recovered from a final view. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P World : Type}

/-- The actual decorated entry, fixed allocator and reached World form one state. -/
abbrev GhostFixedState (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P World : Type) :=
  ((State n mlSource KemSK P × Log n) × RegistrationNativeG3FirstTouch.Alloc n) × World

/-- The internal controller relation retains exactly the same log in addition to the complete material/fallback and live-reference relation. -/
def GhostFixedRelated (first second : GhostFixedState n mlSource KemSK P World) : Prop :=
  FixedEntryRelated ((first.1.1.1, first.1.2), first.2) ((second.1.1.1, second.1.2), second.2) ∧
    first.1.1.2 = second.1.1.2

private theorem build_note_material (session : Nat) (first second : State n mlSource KemSK P)
    (related : EntryMemoRelation first second) (reply : Option PqxdhServerRegistrationPublication.Response) (log : Log n) :
    buildNote session first reply log = buildNote session second reply log := by
  have token : (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session first).1 =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session second).1 := by
    calc
      _ = (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session (entryFrame first)).1 := rfl
      _ = (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session (entryFrame second)).1 :=
        congrArg (fun state => (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session state).1) related.1.1
      _ = _ := rfl
  unfold buildNote
  rw [token]
  cases (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session second).1 <;>
    cases reply <;> simp only [entry_slot_eq first second related.1]

private theorem finish_note_material (index : Nat) (first second : State n mlSource KemSK P)
    (related : EntryMemoRelation first second)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain)
    (log : Log n) : finishNote index first query log = finishNote index second query log := by
  rcases query with initial | ⟨owner, oneTime, driver | ready⟩
  · rfl
  · rfl
  · cases ready with
    | fail error => rfl
    | div => rfl
    | ok result =>
      cases result with
      | none => rfl
      | some completed => simp only [finishNote, entry_slot_eq first second related.1]

private def fixedTapResult {S L A : Type} (note : S → A → L → L) (before : S) (log : L)
    (result : A × ((S × RegistrationNativeG3FirstTouch.Alloc n) × World)) :
    A × (((S × L) × RegistrationNativeG3FirstTouch.Alloc n) × World) :=
  (result.1, (((result.2.1.1, note before result.1 log), result.2.1.2), result.2.2))

private theorem fixed_state_map {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := by
  change (work before >>= fun result => pure (observe result.1, result.2)) = _
  rw [bind_pure_comp]
  rfl

private theorem fixed_tap_run {I S L : Type} {spec : OracleSpec I}
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (note : (query : spec.Domain) → S → spec.Range query → L → L)
    (query : spec.Domain) (before : S) (log : L) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (physical : World) :
    (entryFixedProbHandler world outputs (fun query => tap (impl query) (note query)) query).run
        (((before, log), alloc), physical) =
      fixedTapResult (note query) before log <$>
        (entryFixedProbHandler world outputs impl query).run ((before, alloc), physical) := by
  simp only [entryFixedProbHandler, entryFixedHandler, tap, StateT.run, simulateQ_map,
    fixed_state_map, Functor.map_map, fixedTapResult, Prod.map_def, id_eq]

private theorem fixed_tap_relation {I : Type} {spec : OracleSpec I}
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n))))
    (note : (query : spec.Domain) → State n mlSource KemSK P → spec.Range query → Log n → Log n)
    (query : spec.Domain) (first second : GhostFixedState n mlSource KemSK P World)
    (related : GhostFixedRelated first second)
    (held : RelTriple
      ((entryFixedProbHandler world firstTable impl query).run ((first.1.1.1, first.1.2), first.2))
      ((entryFixedProbHandler world secondTable impl query).run ((second.1.1.1, second.1.2), second.2))
      (fun left right => left.1 = right.1 ∧ FixedEntryRelated left.2 right.2))
    (same : ∀ reply log, note query first.1.1.1 reply log = note query second.1.1.1 reply log) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun query => tap (impl query) (note query)) query).run first)
      ((entryFixedProbHandler world secondTable (fun query => tap (impl query) (note query)) query).run second)
      (fun left right => left.1 = right.1 ∧ GhostFixedRelated left.2 right.2) := by
  rcases first with ⟨⟨⟨first, firstLog⟩, firstAlloc⟩, before⟩
  rcases second with ⟨⟨⟨second, secondLog⟩, secondAlloc⟩, after⟩
  rw [fixed_tap_run, fixed_tap_run]
  apply relTriple_map
  apply relTriple_post_mono held
  intro left right pair
  refine ⟨pair.1, pair.2, ?_⟩
  change note query first left.1 firstLog = note query second right.1 secondLog
  have logEq : firstLog = secondLog := related.2
  rw [pair.1, logEq]
  exact same right.1 secondLog

private theorem fixed_map_run {S A B : Type}
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryPointSpec n)) A)
    (f : A → B) (before : (S × RegistrationNativeG3FirstTouch.Alloc n) × World) :
    (entryFixedProbHandler world outputs (fun (_ : Unit) => f <$> work) ()).run before =
      Prod.map f id <$> (entryFixedProbHandler world outputs (fun (_ : Unit) => work) ()).run before := by
  simp only [entryFixedProbHandler, entryFixedHandler, StateT.run, fixed_state_map,
    simulateQ_map, Functor.map_map, Prod.map_def, id_eq]

private theorem tap_map {S L A B : Type} (f : A → B)
    (work : StateT S (OracleComp (EntryPointSpec n)) A) (note : S → B → L → L) :
    tap (f <$> work) note = f <$> tap work (fun before reply log => note before (f reply) log) := by
  funext before
  simp only [tap, StateT.run, fixed_state_map, Functor.map_map, Prod.map_def, id_eq]

private theorem ghost_fixed_controller_run {I A : Type} {spec : OracleSpec I}
    (left right : QueryImpl spec (StateT (GhostFixedState n mlSource KemSK P World) ProbComp))
    (step : ∀ query first second, GhostFixedRelated first second →
      RelTriple ((left query).run first) ((right query).run second)
        (fun a b => a.1 = b.1 ∧ GhostFixedRelated a.2 b.2))
    (work : OracleComp spec A) (first second : GhostFixedState n mlSource KemSK P World)
    (related : GhostFixedRelated first second) :
    RelTriple ((simulateQ left work).run first) ((simulateQ right work).run second)
      (fun a b => a.1 = b.1 ∧ GhostFixedRelated a.2 b.2) := by
  induction work using OracleComp.inductionOn generalizing first second with
  | pure value => exact relTriple_pure_pure ⟨rfl, related⟩
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    apply relTriple_bind (step query first second related)
    intro a b pair
    rcases a with ⟨answer, after⟩
    rcases b with ⟨other, reached⟩
    rcases pair with ⟨same, states⟩
    change answer = other at same
    subst other
    exact ih answer after reached states

section Finish
variable {I : Type} {base : OracleSpec I}
variable (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (materials : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (firstTable slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (secondTable slot)).1)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
local notation "tappedFinish" => ghostPointFinishHandler
  (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) setup.hmac old setup wire index packet
local notation "plainFinish" => entryPointFinishHandler
  (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) setup.hmac old setup wire index packet
include materials

/-- Every actual decorated hidden Finish query preserves the material relation and the SAME original early note, whether its later opening/install succeeds, fails or refuses. -/
theorem ghost_fixed_finish_step
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain)
    (first second : GhostFixedState n mlSource KemSK P World) (related : GhostFixedRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable tappedFinish query).run first)
      ((entryFixedProbHandler world secondTable tappedFinish query).run second)
      (fun left right => left.1 = right.1 ∧ GhostFixedRelated left.2 right.2) := by
  change RelTriple
    ((entryFixedProbHandler world firstTable
      (fun query => tap (plainFinish query) (fun before _ log => finishNote index before query log)) query).run first)
    ((entryFixedProbHandler world secondTable
      (fun query => tap (plainFinish query) (fun before _ log => finishNote index before query log)) query).run second) _
  apply fixed_tap_relation world firstTable secondTable plainFinish _ query first second related
  · exact entry_fixed_finish_step world firstTable secondTable materials old setup wire index packet query _ _ related.1
  · intro reply log
    exact finish_note_material index first.1.1.1 second.1.1.1 related.1.1 query log

/-- The complete original decorated hidden Finish couples its literal public reply, actual original log, internal memo/allocator and reached World for material-equal tables. -/
theorem ghost_fixed_finish_relation
    (first second : GhostFixedState n mlSource KemSK P World) (related : GhostFixedRelated first second) :
    RelTriple
      ((simulateQ (entryFixedProbHandler world firstTable tappedFinish)
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run first)
      ((simulateQ (entryFixedProbHandler world secondTable tappedFinish)
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run second)
      (fun left right => left.1 = right.1 ∧ GhostFixedRelated left.2 right.2) :=
  ghost_fixed_controller_run _ _
    (ghost_fixed_finish_step world firstTable secondTable materials old setup wire index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client first second related

end Finish

section Build
variable {I E : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8))
local notation "actualBuild" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build
  (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true)
  setup credential view failure allocation erased reservePeer helper writer hmac handle application
local notation "replyMap" => fun result => RegistrationNativeRawAdapter.responseOption
  (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result)

/-- The actual public Build reply and its original note stay identical under the material/fallback relation. The complete original one-use frontend and every publication failure remain. -/
theorem ghost_fixed_build_relation
    (first second : GhostFixedState n mlSource KemSK P World) (related : GhostFixedRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) =>
        tap (replyMap <$> entryPointLift actualBuild) (buildNote handle)) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) =>
        tap (replyMap <$> entryPointLift actualBuild) (buildNote handle)) ()).run second)
      (fun left right => left.1 = right.1 ∧ GhostFixedRelated left.2 right.2) := by
  have noted := fixed_tap_relation world firstTable secondTable
    (fun (_ : Unit) => entryPointLift actualBuild)
    (fun (_ : Unit) before reply log => buildNote handle before (replyMap reply) log)
    () first second related
    (entry_fixed_build_relation setup credential view failure allocation erased reservePeer helper writer hmac
      handle application world firstTable secondTable _ _ related.1)
    (fun reply log => build_note_material handle first.1.1.1 second.1.1.1 related.1.1 (replyMap reply) log)
  simp only [tap_map, fixed_map_run]
  apply relTriple_map
  apply relTriple_post_mono noted
  intro left right pair
  exact ⟨congrArg replyMap pair.1, pair.2⟩

end Build
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostFixedState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostFixedState

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostFixedState excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostFixedRelated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostFixedRelated

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostFixedRelated excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_finish_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_finish_step

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_finish_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_finish_step]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_finish_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_finish_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_finish_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_finish_step]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_build_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_build_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_build_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_build_relation]
