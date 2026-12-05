-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditFixedFamily

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Lift the actual decorated fixed-table relation through the original archive annotation and native-command lowering. Archives and original Ghost logs remain distinct state coordinates. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P World : Type}

/-- The complete original EA frame omits only the private entry memo. Its archive, created startup value and start snapshot remain. -/
def ghostEAFrame (before : EA n mlSource KemSK P) : EA n mlSource KemSK P :=
  {before with entry := entryFrame before.entry}

/-- Decorated EA, fixed allocator and actual reached World. -/
abbrev GhostEAFixedState (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P World : Type) :=
  ((EA n mlSource KemSK P × Log n) × RegistrationNativeG3FirstTouch.Alloc n) × World

/-- The internal fixed-table relation also shares the complete actual archive/startup frame, while retaining the original independent note log. -/
def GhostEAFixedRelated (first second : GhostEAFixedState n mlSource KemSK P World) : Prop :=
  GhostFixedRelated (((first.1.1.1.entry, first.1.1.2), first.1.2), first.2)
    (((second.1.1.1.entry, second.1.1.2), second.1.2), second.2) ∧
      ghostEAFrame first.1.1.1 = ghostEAFrame second.1.1.1

private noncomputable def annotatedEA (before : EA n mlSource KemSK P) (after : State n mlSource KemSK P) :
    EA n mlSource KemSK P :=
  {before with
    entry := after
    archive := before.archive ++ fields before.created (native zeroRoots before.entry) ++
      (fields before.created (native zeroRoots after) ++ ephemeral (native zeroRoots after))}

private noncomputable def fixedAnnotatedResult {A : Type} (before : EA n mlSource KemSK P × Log n)
    (result : A × GhostFixedState n mlSource KemSK P World) : A × GhostEAFixedState n mlSource KemSK P World :=
  (result.1, (((annotatedEA before.1 result.2.1.1.1, result.2.1.1.2), result.2.1.2), result.2.2))

private theorem annotated_frame
    (first second : EA n mlSource KemSK P) (frames : ghostEAFrame first = ghostEAFrame second)
    (firstEntry secondEntry : State n mlSource KemSK P) (entries : EntryMaterialEq firstEntry secondEntry) :
    ghostEAFrame (annotatedEA first firstEntry) = ghostEAFrame (annotatedEA second secondEntry) := by
  have entering : native zeroRoots first.entry = native zeroRoots second.entry := by
    change native zeroRoots (entryFrame first.entry) = native zeroRoots (entryFrame second.entry)
    exact congrArg (native zeroRoots) (congrArg (fun state => state.entry) frames)
  have reached := entry_native_eq firstEntry secondEntry entries zeroRoots
  have created := congrArg (fun state => state.created) frames
  have archive := congrArg (fun state => state.archive) frames
  have start := congrArg (fun state => state.start) frames
  change first.created = second.created at created
  change first.archive = second.archive at archive
  change first.start = second.start at start
  have joined : first.archive ++ fields first.created (native zeroRoots first.entry) ++
        (fields first.created (native zeroRoots firstEntry) ++ ephemeral (native zeroRoots firstEntry)) =
      second.archive ++ fields second.created (native zeroRoots second.entry) ++
        (fields second.created (native zeroRoots secondEntry) ++ ephemeral (native zeroRoots secondEntry)) := by
    rw [archive, created, entering, reached]
  change (⟨entryFrame firstEntry,
      first.archive ++ fields first.created (native zeroRoots first.entry) ++
        (fields first.created (native zeroRoots firstEntry) ++ ephemeral (native zeroRoots firstEntry)),
      first.created, first.start⟩ : EA n mlSource KemSK P) =
    ⟨entryFrame secondEntry,
      second.archive ++ fields second.created (native zeroRoots second.entry) ++
        (fields second.created (native zeroRoots secondEntry) ++ ephemeral (native zeroRoots secondEntry)),
      second.created, second.start⟩
  rw [entries.1, joined, created, start]

private theorem annotated_related {A : Type}
    (first second : EA n mlSource KemSK P × Log n) (frames : ghostEAFrame first.1 = ghostEAFrame second.1)
    (left right : A × GhostFixedState n mlSource KemSK P World)
    (pair : left.1 = right.1 ∧ GhostFixedRelated left.2 right.2) :
    (fixedAnnotatedResult first left).1 = (fixedAnnotatedResult second right).1 ∧
      GhostEAFixedRelated (fixedAnnotatedResult first left).2 (fixedAnnotatedResult second right).2 := by
  exact ⟨pair.1, pair.2, annotated_frame first.1 second.1 frames _ _ pair.2.1.1.1⟩

private theorem state_map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  change (work before >>= fun result => pure (f result.1, result.2)) = _
  rw [bind_pure_comp]
  rfl

/-- The fixed named-miss interpreter beside the literal complete World, retaining local source state, allocator and the whole reached World. -/
noncomputable def entryWorldFixedProbHandler {J S : Type} {spec : OracleSpec J}
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT World ProbComp))
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryWorldPointSpec n)))) :
    QueryImpl spec (StateT ((S × RegistrationNativeG3FirstTouch.Alloc n) × World) ProbComp) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ world ((entryWorldFixedHandler outputs impl query).run before.1)).run before.2

/-- The original restricted-to-World embedding commutes with the fixed service on every state coordinate and reply. No accounting projection or World reconstruction is used. -/
theorem entry_fixed_world_lift {J S : Type} {spec : OracleSpec J}
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT World ProbComp))
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (query : spec.Domain) (before : (S × RegistrationNativeG3FirstTouch.Alloc n) × World) :
    (entryWorldFixedProbHandler world outputs (fun query => entryPointLiftWorld (impl query)) query).run before =
      (entryFixedProbHandler (world ∘ₛ PqxdhRecordLiftInterface.effectLift) outputs impl query).run before := by
  have localSource := entry_point_world_fixed outputs ((impl query).run before.1.1) before.1.2
  have actual := congrArg (fun work : OracleComp (PqxdhRecordLiftInterface.WorldSpec n)
      ((spec.Range query × S) × RegistrationNativeG3FirstTouch.Alloc n) =>
    (fun result : (spec.Range query × (S × RegistrationNativeG3FirstTouch.Alloc n)) × World =>
      (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ world ((fun result : (spec.Range query × S) × RegistrationNativeG3FirstTouch.Alloc n =>
          (result.1.1, (result.1.2, result.2))) <$> work)).run before.2) localSource
  simpa only [entryWorldFixedProbHandler, entryWorldFixedHandler, entryPointLiftWorld,
    entryFixedProbHandler, entryFixedHandler, StateT.run, simulateQ_map,
    state_map_apply, Functor.map_map, ← QueryImpl.simulateQ_compose] using actual

section Environment
variable {E I : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (materials : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (firstTable slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (secondTable slot)).1)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
local notation "pointA" => ghostPointAnnotated setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper true selectedAccept selected prepared

private theorem fixed_annotation_run
    (outputs : RegistrationNativeG3FirstTouch.Table n) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : EA n mlSource KemSK P × Log n) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (physical : World) :
    (entryFixedProbHandler world outputs pointA query).run ((before, alloc), physical) =
      fixedAnnotatedResult before <$>
        (entryFixedProbHandler world outputs
          (ghostPointTemplate setup checks representation before.1.created selected prepared.pairs prepared.publicKey prepared.challenge
            writer credential view failure allocation reserveRegistration reservePeer erased helper
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) selectedAccept)
          (.inl (before.1.entry.parsedAccepts, query))).run (((before.1.entry, before.2), alloc), physical) := by
  simp only [entryFixedProbHandler, entryFixedHandler, ghostPointAnnotated, StateT.run, simulateQ_map,
    state_map_apply, Functor.map_map, fixedAnnotatedResult, annotatedEA]
  rfl

include materials
/-- The actual before/after archive annotation retains the complete Ghost/material relation. Both recorded native renderings and the returned note log are shared; created/start remain the original values. -/
theorem ghost_fixed_annotation_relation
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (first second : GhostEAFixedState n mlSource KemSK P World) (related : GhostEAFixedRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable pointA query).run first)
      ((entryFixedProbHandler world secondTable pointA query).run second)
      (fun left right => left.1 = right.1 ∧ GhostEAFixedRelated left.2 right.2) := by
  rcases first with ⟨⟨⟨first, firstLog⟩, firstAlloc⟩, physical⟩
  rcases second with ⟨⟨⟨second, secondLog⟩, secondAlloc⟩, other⟩
  have created : first.created = second.created := congrArg (fun state => state.created) related.2
  have parsed : first.entry.parsedAccepts = second.entry.parsedAccepts :=
    congrArg (fun state => state.entry.parsedAccepts) related.2
  rw [fixed_annotation_run, fixed_annotation_run, ← created, ← parsed]
  apply relTriple_map
  apply relTriple_post_mono (ghost_fixed_template_relation world firstTable secondTable materials setup checks representation
    first.created selected prepared.pairs prepared.publicKey prepared.challenge writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept (.inl (first.entry.parsedAccepts, query))
    (((first.entry, firstLog), firstAlloc), physical) (((second.entry, secondLog), secondAlloc), other) related.1)
  intro left right pair
  exact annotated_related (first, firstLog) (second, secondLog) related.2 left right pair

omit primitive materials in
private theorem ea_controller_run {J A : Type} {spec : OracleSpec J}
    (left right : QueryImpl spec (StateT (GhostEAFixedState n mlSource KemSK P World) ProbComp))
    (step : ∀ query first second, GhostEAFixedRelated first second →
      RelTriple ((left query).run first) ((right query).run second)
        (fun a b => a.1 = b.1 ∧ GhostEAFixedRelated a.2 b.2))
    (work : OracleComp spec A) (first second : GhostEAFixedState n mlSource KemSK P World)
    (related : GhostEAFixedRelated first second) :
    RelTriple ((simulateQ left work).run first) ((simulateQ right work).run second)
      (fun a b => a.1 = b.1 ∧ GhostEAFixedRelated a.2 b.2) := by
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

local notation "pointS" => ghostPointStep setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper true selectedAccept selected prepared

/-- The unchanged native-command lowering retains the actual archive/log and material relation for each complete environment command. -/
theorem ghost_fixed_step_relation (command : RegistrationNativeEntropyInterface.EnvSpec.Domain)
    (first second : GhostEAFixedState n mlSource KemSK P World) (related : GhostEAFixedRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable pointS command).run first)
      ((entryFixedProbHandler world secondTable pointS command).run second)
      (fun left right => left.1 = right.1 ∧ GhostEAFixedRelated left.2 right.2) := by
  rcases first with ⟨⟨first, firstAlloc⟩, physical⟩
  rcases second with ⟨⟨second, secondAlloc⟩, other⟩
  change RelTriple
    ((entryFixedProbHandler world firstTable (fun (_ : Unit) => simulateQ pointA
      (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val))) ()).run ((first, firstAlloc), physical))
    ((entryFixedProbHandler world secondTable (fun (_ : Unit) => simulateQ pointA
      (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val))) ()).run ((second, secondAlloc), other)) _
  rw [← entry_fixed_program_nested, ← entry_fixed_program_nested]
  exact ea_controller_run _ _
    (ghost_fixed_annotation_relation world firstTable secondTable materials setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val)) _ _ related

/-- Arbitrary adaptive environment work retains the same literal archive/log and reached World under the internal fixed-table material relation. -/
theorem ghost_fixed_environment_relation {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (first second : GhostEAFixedState n mlSource KemSK P World) (related : GhostEAFixedRelated first second) :
    RelTriple
      ((simulateQ (entryFixedProbHandler world firstTable pointS) work).run first)
      ((simulateQ (entryFixedProbHandler world secondTable pointS) work).run second)
      (fun left right => left.1 = right.1 ∧ GhostEAFixedRelated left.2 right.2) :=
  ea_controller_run _ _
    (ghost_fixed_step_relation world firstTable secondTable materials setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared) work first second related

variable (fullWorld : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT World ProbComp))
local notation "pointWS" => ghostPointWorldStep setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper true selectedAccept selected prepared

/-- Each complete actual World-level environment command retains its literal full World and original EA/log material relation. -/
theorem ghost_fixed_world_step_relation (command : RegistrationNativeEntropyInterface.EnvSpec.Domain)
    (first second : GhostEAFixedState n mlSource KemSK P World) (related : GhostEAFixedRelated first second) :
    RelTriple
      ((entryWorldFixedProbHandler fullWorld firstTable pointWS command).run first)
      ((entryWorldFixedProbHandler fullWorld secondTable pointWS command).run second)
      (fun left right => left.1 = right.1 ∧ GhostEAFixedRelated left.2 right.2) := by
  change RelTriple
    ((entryWorldFixedProbHandler fullWorld firstTable (fun query => entryPointLiftWorld (pointS query)) command).run first)
    ((entryWorldFixedProbHandler fullWorld secondTable (fun query => entryPointLiftWorld (pointS query)) command).run second) _
  rw [entry_fixed_world_lift, entry_fixed_world_lift]
  exact ghost_fixed_step_relation (fullWorld ∘ₛ PqxdhRecordLiftInterface.effectLift) firstTable secondTable materials
    setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
    selectedAccept selected prepared command first second related

/-- Arbitrary adaptive environment work beside the original full World retains the exact actual log/archive and material relation. -/
theorem ghost_fixed_world_environment_relation {A : Type} (work : OracleComp RegistrationNativeEntropyInterface.EnvSpec A)
    (first second : GhostEAFixedState n mlSource KemSK P World) (related : GhostEAFixedRelated first second) :
    RelTriple
      ((simulateQ (entryWorldFixedProbHandler fullWorld firstTable pointWS) work).run first)
      ((simulateQ (entryWorldFixedProbHandler fullWorld secondTable pointWS) work).run second)
      (fun left right => left.1 = right.1 ∧ GhostEAFixedRelated left.2 right.2) :=
  ea_controller_run _ _
    (ghost_fixed_world_step_relation firstTable secondTable materials setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared fullWorld) work first second related

end Environment
/-- The actual cold initialized EA/log supplies the complete fixed-table relation internally, from any reached World. No caller supplies a memo, capacity, phase or live-reference certificate. -/
theorem ghost_fixed_initial_related (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) (world : World) :
    GhostEAFixedRelated
      (((RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, []),
        PqxdhRegistrationJointKemSecondEntry.emptyAlloc), world)
      (((RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, []),
        PqxdhRegistrationJointKemSecondEntry.emptyAlloc), world) := by
  have held := entry_point_startup_invariant previous initial
  have memo : EntryMemoRelation
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial).entry
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial).entry :=
    ⟨⟨rfl, fun _ => rfl⟩, fun _ _ _ _ => rfl⟩
  have fixed : EntryFixedInvariant
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial).entry
      PqxdhRegistrationJointKemSecondEntry.emptyAlloc := ⟨held.1.1, held.1.2.1, held.1.2.2.1⟩
  exact ⟨⟨⟨memo, rfl, fixed, fixed, held.2, held.2, rfl⟩, rfl⟩, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostEAFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostEAFrame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostEAFrame excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostEAFixedState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostEAFixedState

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostEAFixedState excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostEAFixedRelated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostEAFixedRelated

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostEAFixedRelated excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldFixedProbHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldFixedProbHandler

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldFixedProbHandler includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldFixedHandler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_world_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_world_lift

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_world_lift includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_fixed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_annotation_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_annotation_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_annotation_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_template_relation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_step_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_step_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_step_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_annotation_relation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_environment_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_environment_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_environment_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_step_relation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_world_step_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_world_step_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_world_step_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_world_lift]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_world_environment_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_world_environment_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_world_environment_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_world_step_relation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_initial_related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_initial_related

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_initial_related includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_startup_invariant]
