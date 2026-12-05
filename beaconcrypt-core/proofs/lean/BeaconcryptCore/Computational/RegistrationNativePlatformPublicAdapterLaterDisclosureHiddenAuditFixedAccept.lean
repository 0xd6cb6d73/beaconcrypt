-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditGhostFixedControllers

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Arbitrary retention preserves the memo/allocator relation, while live-reference coverage is restored at the complete actual Accept boundary using its supported source execution. It is not assumed for an arbitrary ready query. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P World : Type}

private theorem coins_support {A : Type} (work : ProbComp A) :
    support (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins (n := n) work) = support work := by
  change support (OracleComp.liftComp work (EnvEffects n)) = support work
  exact OracleComp.support_liftComp work

private theorem full_simulation_support {I J A : Type} {spec : OracleSpec I} {lower : OracleSpec J}
    (impl : QueryImpl spec (OracleComp lower))
    (full : ∀ query, support (impl query) = Set.univ) (work : OracleComp spec A) :
    support (simulateQ impl work) = support work := by
  induction work using OracleComp.inductionOn with
  | pure reply => simp only [simulateQ_pure, support_pure]
  | query_bind query next ih =>
    ext value
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff, full, ih,
      Set.mem_univ, mem_support_query]

private theorem point_uniform_support {A : Type} (work : OracleComp (EntryPointSpec n) A) :
    support (simulateQ entryPointUniform work) = support work := by
  apply full_simulation_support entryPointUniform _ work
  intro query
  rcases query with effect | point
  · simp only [entryPointUniform, support_query]
  · change support (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins
      (n := n) ($ᵗ PqxdhServerAuthKeySchedule.Output)) = Set.univ
    exact (coins_support _).trans (support_uniformSample _)

private theorem fixed_forward {S A : Type}
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : S) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (initial : World) :
    (entryFixedProbHandler world outputs (fun (_ : Unit) => entryPointLift work) ()).run ((before, alloc), initial) =
      (fun result => (result.1.1, ((result.1.2, alloc), result.2))) <$>
        (simulateQ world (work.run before)).run initial := by
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ world ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (entryPointFixed outputs) (simulateQ entryPointEnv (work.run before))).run alloc)).run initial = _
  rw [entry_point_fixed_env]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]

private theorem fixed_original_source_support {S A : Type}
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryPointSpec n)) A)
    (before : S) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (initial : World)
    (result : A × ((S × RegistrationNativeG3FirstTouch.Alloc n) × World))
    (reached : result ∈ support ((entryFixedProbHandler world outputs (fun (_ : Unit) => work) ()).run
      ((before, alloc), initial))) :
    (result.1, result.2.1.1) ∈ support (simulateQ entryPointUniform (work.run before)) := by
  simp only [entryFixedProbHandler, StateT.run, support_map] at reached
  obtain ⟨outer, outside, rfl⟩ := reached
  have nested : outer.1 ∈ support ((entryFixedHandler outputs (fun (_ : Unit) => work) ()).run (before, alloc)) := by
    apply OracleComp.support_simulateQ_run'_subset world _ initial
    rw [StateT.run'_eq, support_map]
    exact ⟨outer, outside, rfl⟩
  simp only [entryFixedHandler, StateT.run, support_map] at nested
  obtain ⟨inner, inside, same⟩ := nested
  have source : inner.1 ∈ support (work.run before) := by
    apply OracleComp.support_simulateQ_run'_subset (entryPointFixed outputs) _ alloc
    rw [StateT.run'_eq, support_map]
    exact ⟨inner, inside, rfl⟩
  rw [point_uniform_support]
  have pair := congrArg (fun result => (result.1, result.2.1)) same
  simpa only using pair ▸ source

/-- The internal Accept relation preserves the memo, exact allocator and reached World; live-token coverage is supplied at the complete controller boundary. -/
def FixedAcceptRelated (first second : FixedEntryState n mlSource KemSK P World) : Prop :=
  EntryMemoRelation first.1.1 second.1.1 ∧ first.1.2 = second.1.2 ∧
    EntryFixedInvariant first.1.1 first.1.2 ∧ EntryFixedInvariant second.1.1 second.1.2 ∧ first.2 = second.2

private theorem fixed_invariant_frame (before after : State n mlSource KemSK P)
    (alloc : RegistrationNativeG3FirstTouch.Alloc n) (holds : EntryFixedInvariant before alloc)
    (entries : after.entries = before.entries) (flight : after.inFlight = before.inFlight) :
    EntryFixedInvariant after alloc := by
  unfold EntryFixedInvariant EntryCoverage EntryMemoSupported entryPoints at *
  simpa only [entries, flight] using holds

private theorem memo_frame (first second afterFirst afterSecond : State n mlSource KemSK P)
    (related : EntryMemoRelation first second)
    (frames : entryFrame afterFirst = entryFrame afterSecond)
    (firstEntries : afterFirst.entries = first.entries) (secondEntries : afterSecond.entries = second.entries)
    (firstFlight : afterFirst.inFlight = first.inFlight) (_secondFlight : afterSecond.inFlight = second.inFlight) :
    EntryMemoRelation afterFirst afterSecond := by
  refine ⟨⟨frames, ?_⟩, ?_⟩
  · intro point
    rw [firstEntries, secondEntries]
    exact related.1.2 point
  · intro reference received atom assigned
    rw [firstEntries, secondEntries]
    apply related.2 reference (firstFlight ▸ received) atom
    simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf, firstFlight] using assigned

private theorem basic_frame (first second afterFirst afterSecond : State n mlSource KemSK P)
    (alloc : RegistrationNativeG3FirstTouch.Alloc n) (before reached : World)
    (related : FixedAcceptRelated ((first, alloc), before) ((second, alloc), before))
    (frames : entryFrame afterFirst = entryFrame afterSecond)
    (firstEntries : afterFirst.entries = first.entries) (secondEntries : afterSecond.entries = second.entries)
    (firstFlight : afterFirst.inFlight = first.inFlight) (secondFlight : afterSecond.inFlight = second.inFlight) :
    FixedAcceptRelated ((afterFirst, alloc), reached) ((afterSecond, alloc), reached) :=
  ⟨memo_frame first second afterFirst afterSecond related.1 frames firstEntries secondEntries firstFlight secondFlight,
    rfl, fixed_invariant_frame first afterFirst alloc related.2.2.1 firstEntries firstFlight,
    fixed_invariant_frame second afterSecond alloc related.2.2.2.1 secondEntries secondFlight, rfl⟩

private theorem controller_with_support {A B : Type} (left : ProbComp A) (right : ProbComp B)
    {R : A → B → Prop} (coupled : RelTriple left right R) :
    RelTriple left right (fun a b => R a b ∧ a ∈ support left ∧ b ∈ support right) := by
  obtain ⟨joint, related⟩ := relTriple_iff_relWP.1 coupled
  exact relTriple_iff_relWP.2 ⟨joint, related.and (ae_mem_support_prod joint)⟩

private theorem controller_original_support {ι A : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT World ProbComp)) (work : OracleComp spec A) (before : World)
    (result : A × World) (reached : result ∈ support ((simulateQ impl work).run before)) :
    result.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset impl work before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, reached, rfl⟩

private theorem accept_receive_step
    (world : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (materials : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (firstTable slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (secondTable slot)).1)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedAcceptRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable (entryReceivePoint source hmac) query).run first)
      ((entryFixedProbHandler world secondTable (entryReceivePoint source hmac) query).run second)
      (fun left right => left.1 = right.1 ∧ FixedAcceptRelated left.2 right.2) := by
  rcases first with ⟨⟨first, firstAlloc⟩, before⟩
  rcases second with ⟨⟨second, secondAlloc⟩, other⟩
  rcases related with ⟨related, allocated, firstInv, secondInv, shared⟩
  change firstAlloc = secondAlloc at allocated
  change before = other at shared
  subst secondAlloc
  subst other
  change RelTriple
    ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ world ((entryReceiveFixed firstTable source hmac query).run (first, firstAlloc))).run before)
    ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ world ((entryReceiveFixed secondTable source hmac query).run (second, firstAlloc))).run before) _
  apply relTriple_map
  apply relTriple_post_mono (controller_with_support _ _
    (entry_receive_fixed_relation world firstTable secondTable materials source hmac query
      first second firstAlloc related firstInv before))
  intro left right relation
  rcases relation with ⟨⟨reply, memos, allocated, worlds⟩, leftSupport, rightSupport⟩
  exact ⟨reply, memos, allocated,
    entry_receive_fixed_invariant firstTable source hmac query first firstAlloc firstInv left.1
      (controller_original_support world _ before left leftSupport),
    entry_receive_fixed_invariant secondTable source hmac query second firstAlloc secondInv right.1
      (controller_original_support world _ before right rightSupport),
    worlds⟩

private theorem fixed_old_run
    (world : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : State n mlSource KemSK P) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (initial : World) :
    (entryFixedProbHandler world outputs (fun query => entryPointLift
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query)) query).run
        ((before, alloc), initial) =
      (fun result => (result.1.1,
        ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before result.1.2, alloc), result.2))) <$>
        (simulateQ world ((old query).run
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before))).run initial := by
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ world ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (entryPointFixed outputs) (simulateQ entryPointEnv
        ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query).run before))).run alloc)).run initial = _
  rw [entry_point_fixed_env]
  have operation : (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query).run before =
      (fun result => (result.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before result.2)) <$>
        (old query).run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before) := rfl
  rw [operation]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]

private theorem accept_old_step
    (world : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedAcceptRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun query => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query)) query).run first)
      ((entryFixedProbHandler world secondTable (fun query => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query)) query).run second)
      (fun left right => left.1 = right.1 ∧ FixedAcceptRelated left.2 right.2) := by
  rcases first with ⟨⟨first, firstAlloc⟩, before⟩
  rcases second with ⟨⟨second, secondAlloc⟩, other⟩
  rcases related with ⟨related, allocated, firstInv, secondInv, shared⟩
  change firstAlloc = secondAlloc at allocated
  change before = other at shared
  subst secondAlloc
  subst other
  rw [fixed_old_run, fixed_old_run, ← entry_tail_eq first second related.1]
  apply PqxdhServerAuthEntryFactor.relTriple_map_same
  intro result _
  exact ⟨rfl, leave_tail_entry_relation first second related result.1.2, rfl,
    fixed_invariant_frame first _ firstAlloc firstInv rfl rfl,
    fixed_invariant_frame second _ firstAlloc secondInv rfl rfl, rfl⟩


private theorem state_map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  change (work before >>= fun result => pure (f result.1, result.2)) = _
  rw [bind_pure_comp]
  rfl

private theorem accept_retained_step
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedAcceptRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready))) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready))) ()).run second)
      (fun left right => left.1 = right.1 ∧ FixedAcceptRelated left.2 right.2) := by
  rcases first with ⟨⟨first, firstAlloc⟩, before⟩
  rcases second with ⟨⟨second, secondAlloc⟩, other⟩
  have allocated : firstAlloc = secondAlloc := related.2.1
  have shared : before = other := related.2.2.2.2
  subst secondAlloc
  subst other
  have fronts : first.front = second.front := congrArg (fun state => state.front) related.1.1.1
  rw [fixed_forward world firstTable
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) ready)) first firstAlloc before,
    fixed_forward world secondTable
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) ready)) second firstAlloc before]
  simp only [StateT.run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain, ← fronts]
  cases stored : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready first.front with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins,
      simulateQ_pure]
    apply relTriple_pure_pure
    exact ⟨rfl, related⟩
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins,
      simulateQ_pure]
    apply relTriple_pure_pure
    exact ⟨rfl, related⟩
  | ok returned =>
    rcases returned with ⟨handle, front⟩
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins,
      simulateQ_pure]
    apply relTriple_pure_pure
    refine ⟨by trivial, basic_frame first second _ _ firstAlloc before before related ?_ rfl rfl rfl rfl⟩
    exact congrArg (fun state => {state with front := front}) related.1.1.1

private theorem accept_side_step
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserve : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedAcceptRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side crypto verify reserve query)) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side crypto verify reserve query)) ()).run second)
      (fun left right => left.1 = right.1 ∧ FixedAcceptRelated left.2 right.2) := by
  rcases first with ⟨⟨first, firstAlloc⟩, before⟩
  rcases second with ⟨⟨second, secondAlloc⟩, other⟩
  have allocated : firstAlloc = secondAlloc := related.2.1
  have shared : before = other := related.2.2.2.2
  subst secondAlloc
  subst other
  have fronts : first.front = second.front := congrArg (fun state => state.front) related.1.1.1
  have platforms : first.platform = second.platform := congrArg (fun state => state.platform) related.1.1.1
  rw [fixed_forward, fixed_forward]
  cases query with
  | view =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run,
      simulateQ_pure]
    apply relTriple_pure_pure
    exact ⟨by simp only [fronts], related⟩
  | pin =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run,
      simulateQ_pure]
    apply relTriple_pure_pure
    exact ⟨by simp only [fronts], related⟩
  | tick =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run,
      simulateQ_pure]
    apply relTriple_pure_pure
    refine ⟨by trivial, basic_frame first second _ _ firstAlloc before before related ?_ rfl rfl rfl rfl⟩
    exact congrArg (fun state => {state with parsedAccepts := state.parsedAccepts + 1}) related.1.1.1
  | authenticate pin packet =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run,
      state_map_apply, simulateQ_map, Functor.map_map, Prod.map_def, id_eq]
    apply PqxdhServerAuthEntryFactor.relTriple_map_same
    intro result _
    exact ⟨rfl, basic_frame first second first second firstAlloc before result.2 related related.1.1.1 rfl rfl rfl rfl⟩
  | reserve =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run,
      state_map_apply, simulateQ_map, Functor.map_map, Prod.map_def, id_eq, ← platforms]
    apply PqxdhServerAuthEntryFactor.relTriple_map_same
    intro result _
    refine ⟨rfl, basic_frame first second _ _ firstAlloc before result.2 related ?_ rfl rfl rfl rfl⟩
    exact congrArg (fun state => {state with platform := result.1.2}) related.1.1.1


/-- Interpreting the original full free controller before or after combining its fixed point and World handlers retains the exact reply and all three state coordinates. -/
theorem entry_fixed_program_nested {I S A : Type} {spec : OracleSpec I}
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (work : OracleComp spec A) (before : S) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (physical : World) :
    (simulateQ (entryFixedProbHandler world outputs impl) work).run ((before, alloc), physical) =
      (entryFixedProbHandler world outputs (fun (_ : Unit) => simulateQ impl work) ()).run ((before, alloc), physical) := by
  have actual := congrArg (fun distribution =>
      (fun result : (A × (S × RegistrationNativeG3FirstTouch.Alloc n)) × World =>
        (result.1.1, (result.1.2, result.2))) <$> distribution)
    (OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
      world (entryFixedHandler outputs impl) work (before, alloc) physical)
  simp only [Functor.map_map] at actual
  change (simulateQ (entryFixedProbHandler world outputs impl) work).run ((before, alloc), physical) = _
  calc
    _ = (fun result : (A × (S × RegistrationNativeG3FirstTouch.Alloc n)) × World =>
          (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ world ((simulateQ (entryFixedHandler outputs impl) work).run (before, alloc))).run physical := by
      have handler : entryFixedProbHandler world outputs impl =
          (world.mapStateTBase (entryFixedHandler outputs impl)).flattenStateT := by
        funext query current
        rfl
      rw [handler]
      simpa only [Function.comp_def, id_map'] using actual.symm
    _ = _ := by
      rw [entry_fixed_nested]
      simp only [entryFixedProbHandler, entryFixedHandler, StateT.run, simulateQ_map,
        state_map_apply, Functor.map_map]

private theorem basic_controller_run {I A : Type} {spec : OracleSpec I}
    (left right : QueryImpl spec (StateT (FixedEntryState n mlSource KemSK P World) ProbComp))
    (step : ∀ query first second, FixedAcceptRelated first second →
      RelTriple ((left query).run first) ((right query).run second)
        (fun a b => a.1 = b.1 ∧ FixedAcceptRelated a.2 b.2))
    (work : OracleComp spec A) (first second : FixedEntryState n mlSource KemSK P World)
    (related : FixedAcceptRelated first second) :
    RelTriple ((simulateQ left work).run first) ((simulateQ right work).run second)
      (fun a b => a.1 = b.1 ∧ FixedAcceptRelated a.2 b.2) := by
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

section Accept
variable (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (materials : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (firstTable slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (secondTable slot)).1)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserve : StateT P ProbComp Bool)
local notation "pointAccept" => entryPointAcceptHandler source hmac old crypto verify reserve
include materials

private theorem fixed_accept_step
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedAcceptRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable pointAccept query).run first)
      ((entryFixedProbHandler world secondTable pointAccept query).run second)
      (fun left right => left.1 = right.1 ∧ FixedAcceptRelated left.2 right.2) := by
  rcases query with (query | ready) | side
  · rcases query with selected | query
    · exact accept_receive_step world firstTable secondTable materials source hmac selected first second related
    · exact accept_old_step world firstTable secondTable old query first second related
  · exact accept_retained_step world firstTable secondTable ready first second related
  · exact accept_side_step world firstTable secondTable crypto verify reserve side first second related

private theorem fixed_accept_complete
    (packet : registration.InitPacket)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedAcceptRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) =>
        entryPointAccept source hmac old crypto verify reserve packet) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) =>
        entryPointAccept source hmac old crypto verify reserve packet) ()).run second)
      (fun left right => left.1 = right.1 ∧ FixedAcceptRelated left.2 right.2) := by
  rcases first with ⟨⟨first, alloc⟩, physical⟩
  rcases second with ⟨⟨second, otherAlloc⟩, otherPhysical⟩
  unfold entryPointAccept
  rw [← entry_fixed_program_nested world firstTable pointAccept,
    ← entry_fixed_program_nested world secondTable pointAccept]
  exact basic_controller_run _ _
    (fixed_accept_step world firstTable secondTable materials source hmac old crypto verify reserve)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) _ _ related

section AcceptCompletion
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

/-- The complete original fixed-table Accept restores live-reference coverage from its actual supported source execution. Its per-query material proof needs no live-reference assumption for an arbitrary retention query. The original ServerOld fact is discharged for the actual agreement callback when this component is composed. -/
theorem entry_fixed_accept_relation
    (hold : ServerOld old) (packet : registration.InitPacket)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedEntryRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) =>
        entryPointAccept source hmac old crypto verify reserve packet) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) =>
        entryPointAccept source hmac old crypto verify reserve packet) ()).run second)
      (fun left right => left.1 = right.1 ∧ FixedEntryRelated left.2 right.2) := by
  have weak : FixedAcceptRelated first second :=
    ⟨related.1, related.2.1, related.2.2.1, related.2.2.2.1, related.2.2.2.2.2.2⟩
  have both := controller_with_support _ _
    (fixed_accept_complete world firstTable secondTable materials source hmac old crypto verify reserve packet first second weak)
  apply relTriple_post_mono both
  intro left right pair
  rcases pair with ⟨⟨same, states⟩, leftSupport, rightSupport⟩
  have leftSource := fixed_original_source_support world firstTable
    (entryPointAccept source hmac old crypto verify reserve packet) first.1.1 first.1.2 first.2 left leftSupport
  have rightSource := fixed_original_source_support world secondTable
    (entryPointAccept source hmac old crypto verify reserve packet) second.1.1 second.1.2 second.2 right rightSupport
  rw [entry_point_accept_source] at leftSource rightSource
  have leftLive := (world_accept_step source hmac old crypto verify reserve hold packet first.1.1
    related.2.2.2.2.1 (left.1, left.2.1.1) leftSource).1
  have rightLive := (world_accept_step source hmac old crypto verify reserve hold packet second.1.1
    related.2.2.2.2.2.1 (right.1, right.2.1.1) rightSource).1
  exact ⟨same, states.1, states.2.1, states.2.2.1, states.2.2.2.1,
    leftLive, rightLive, states.2.2.2.2⟩

end AcceptCompletion
end Accept
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.FixedAcceptRelated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.FixedAcceptRelated

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.FixedAcceptRelated excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_accept_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_accept_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_accept_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_accept_step]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_program_nested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_program_nested

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_program_nested includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_nested]
