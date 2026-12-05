-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditEntryPointFixedWorld

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! The unchanged free entry controllers execute with their actual memo and finite table allocator. Internal relations preserve material, exact concrete fallback outputs, and both memo coverage directions under the actual shared World interpretation. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P World : Type}

/-- The actual entry state, private allocator and reached World form the controller state. -/
abbrev FixedEntryState (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P World : Type) :=
  (State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n) × World

/-- Only the memo's unused assigned seeds may differ. The exact D2 allocator, actual World and both internally maintained memo invariants are shared. -/
def FixedEntryRelated (first second : FixedEntryState n mlSource KemSK P World) : Prop :=
  EntryMemoRelation first.1.1 second.1.1 ∧ first.1.2 = second.1.2 ∧
    EntryFixedInvariant first.1.1 first.1.2 ∧ EntryFixedInvariant second.1.1 second.1.2 ∧
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs first.1.1 ∧
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs second.1.1 ∧ first.2 = second.2

/-- Interpret the fixed restricted controller through the actual reached World, retaining all three state coordinates. -/
noncomputable def entryFixedProbHandler {ι S : Type} {spec : OracleSpec ι}
    (world : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n)))) :
    QueryImpl spec (StateT ((S × RegistrationNativeG3FirstTouch.Alloc n) × World) ProbComp) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ world ((entryFixedHandler outputs impl query).run before.1)).run before.2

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

private theorem fixed_receive_live
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (alloc : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before)
    (result : Bool × (State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryReceiveFixed outputs source hmac query).run (before, alloc))) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1 := by
  rw [entry_receive_fixed_body] at reached
  split at reached
  · cases cached : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup
        source hmac before.entries (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
    | some output =>
      simp only [cached, support_pure, Set.mem_singleton_iff] at reached
      cases reached
      exact fun ready found => List.mem_cons_of_mem _ (prior ready found)
    | none =>
      simp only [cached, support_map] at reached
      obtain ⟨draw, _, equal⟩ := reached
      cases equal
      exact fun ready found => List.mem_cons_of_mem _ (prior ready found)
  · simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact prior

/-- Every coupled fixed receive retains the complete controller relation; no support, D2 or memo certificate is supplied by the eventual client. -/
theorem entry_fixed_receive_step
    (world : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (materials : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (firstTable slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (secondTable slot)).1)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedEntryRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable (entryReceivePoint source hmac) query).run first)
      ((entryFixedProbHandler world secondTable (entryReceivePoint source hmac) query).run second)
      (fun left right => left.1 = right.1 ∧ FixedEntryRelated left.2 right.2) := by
  rcases first with ⟨⟨first, firstAlloc⟩, before⟩
  rcases second with ⟨⟨second, secondAlloc⟩, other⟩
  rcases related with ⟨related, allocated, firstInv, secondInv, firstLive, secondLive, shared⟩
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
    fixed_receive_live firstTable source hmac query first firstAlloc firstLive left.1
      (controller_original_support world _ before left leftSupport),
    fixed_receive_live secondTable source hmac query second firstAlloc secondLive right.1
      (controller_original_support world _ before right rightSupport), worlds⟩

private theorem fixed_invariant_frame (before after : State n mlSource KemSK P)
    (alloc : RegistrationNativeG3FirstTouch.Alloc n) (holds : EntryFixedInvariant before alloc)
    (entries : after.entries = before.entries) (flight : after.inFlight = before.inFlight) :
    EntryFixedInvariant after alloc := by
  unfold EntryFixedInvariant EntryCoverage EntryMemoSupported entryPoints at *
  simpa only [entries, flight] using holds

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

/-- The actual old agreement callback reads the shared tail and restores that same reached tail on each side, retaining each private memo and the entire fixed allocator. -/
theorem entry_fixed_old_step
    (world : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedEntryRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun query => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query)) query).run first)
      ((entryFixedProbHandler world secondTable (fun query => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query)) query).run second)
      (fun left right => left.1 = right.1 ∧ FixedEntryRelated left.2 right.2) := by
  rcases first with ⟨⟨first, firstAlloc⟩, before⟩
  rcases second with ⟨⟨second, secondAlloc⟩, other⟩
  rcases related with ⟨related, allocated, firstInv, secondInv, firstLive, secondLive, shared⟩
  change firstAlloc = secondAlloc at allocated
  change before = other at shared
  subst secondAlloc
  subst other
  rw [fixed_old_run, fixed_old_run, ← entry_tail_eq first second related.1]
  apply PqxdhServerAuthEntryFactor.relTriple_map_same
  intro result _
  exact ⟨rfl, leave_tail_entry_relation first second related result.1.2, rfl,
    fixed_invariant_frame first _ firstAlloc firstInv rfl rfl,
    fixed_invariant_frame second _ firstAlloc secondInv rfl rfl, firstLive, secondLive, rfl⟩

private theorem fixed_controller_run {ι A S T : Type} {spec : OracleSpec ι}
    (left : QueryImpl spec (StateT S ProbComp)) (right : QueryImpl spec (StateT T ProbComp))
    (R : S → T → Prop)
    (step : ∀ query first second, R first second →
      RelTriple ((left query).run first) ((right query).run second)
        (fun a b => a.1 = b.1 ∧ R a.2 b.2))
    (work : OracleComp spec A) (first : S) (second : T) (related : R first second) :
    RelTriple ((simulateQ left work).run first) ((simulateQ right work).run second)
      (fun a b => a.1 = b.1 ∧ R a.2 b.2) := by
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

/-- The complete original adaptive agreement driver preserves the full fixed-table controller relation, including all refusals and arbitrary actual old-callback outcomes. -/
theorem entry_fixed_driver_relation {A : Type}
    (world : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (materials : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (firstTable slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (secondTable slot)).1)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedEntryRelated first second) :
    RelTriple
      ((simulateQ (entryFixedProbHandler world firstTable
        (entryPointDriver source hmac (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old))) work).run first)
      ((simulateQ (entryFixedProbHandler world secondTable
        (entryPointDriver source hmac (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old))) work).run second)
      (fun left right => left.1 = right.1 ∧ FixedEntryRelated left.2 right.2) := by
  apply fixed_controller_run _ _ FixedEntryRelated _ work first second related
  intro query current other holds
  rcases query with selected | query
  · exact entry_fixed_receive_step world firstTable secondTable materials source hmac selected current other holds
  · exact entry_fixed_old_step world firstTable secondTable old query current other holds

private noncomputable def controllerTail {A : Type}
    (work : StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A) :
    StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n)) A := entryPointLift fun before =>
  (fun result => (result.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before result.2)) <$>
    work.run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before)

private theorem controller_tail_run {A : Type}
    (world : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : State n mlSource KemSK P) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (initial : World) :
    (entryFixedProbHandler world outputs (fun (_ : Unit) => controllerTail work) ()).run ((before, alloc), initial) =
      (fun result => (result.1.1,
        ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before result.1.2, alloc), result.2))) <$>
        (simulateQ world (work.run
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before))).run initial := by
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ world ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (entryPointFixed outputs) (simulateQ entryPointEnv
        ((fun result => (result.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before result.2)) <$>
            work.run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before)))).run alloc)).run initial = _
  rw [entry_point_fixed_env]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]

private theorem controller_tail_relation {A : Type}
    (world : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (firstWork secondWork : StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedEntryRelated first second)
    (same : firstWork.run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail first.1.1) =
      secondWork.run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail second.1.1)) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) => controllerTail firstWork) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) => controllerTail secondWork) ()).run second)
      (fun left right => left.1 = right.1 ∧ FixedEntryRelated left.2 right.2) := by
  rcases first with ⟨⟨first, firstAlloc⟩, before⟩
  rcases second with ⟨⟨second, secondAlloc⟩, other⟩
  rcases related with ⟨related, allocated, firstInv, secondInv, firstLive, secondLive, shared⟩
  change firstAlloc = secondAlloc at allocated
  change before = other at shared
  subst secondAlloc
  subst other
  rw [controller_tail_run, controller_tail_run, ← same]
  apply PqxdhServerAuthEntryFactor.relTriple_map_same
  intro result _
  exact ⟨rfl, leave_tail_entry_relation first second related result.1.2, rfl,
    fixed_invariant_frame first _ firstAlloc firstInv rfl rfl,
    fixed_invariant_frame second _ firstAlloc secondInv rfl rfl, firstLive, secondLive, rfl⟩

private theorem controller_posttail_material {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (first second : State n mlSource KemSK P) (related : EntryMemoRelation first second)
    (supported : EntryMemoSupported first)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) first ready)
      setup wire index owner ready
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac first.entries ready)).run before =
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) second ready)
      setup wire index owner ready
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac second.entries ready)).run before := by
  cases ready with
  | fail error => rfl
  | div => rfl
  | ok ready =>
    cases ready with
    | none => rfl
    | some ready =>
      have sharedSlot := entry_slot_eq first second related.1 true ready.reference
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf]
      cases assigned : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true first ready.reference with
      | none =>
        have full := supported_fallback_lookup setup.source setup.hmac first second related supported ready.reference assigned
        rw [full, ← sharedSlot, assigned]
      | some slot =>
        have secondSlot : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true second ready.reference =
            some slot := sharedSlot ▸ assigned
        rw [secondSlot]
        cases cached : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup
            setup.source setup.hmac first.entries ready.reference with
        | none =>
          rw [(entry_lookup_none setup.source setup.hmac first second related.1 ready.reference).mp cached]
        | some output =>
          obtain ⟨other, secondCached, material⟩ := entry_lookup_pair setup.source setup.hmac first second related.1 ready.reference output cached
          rw [secondCached]
          have same := hidden_beacon_posttail_material slot setup wire index owner (.ok (some ready))
            (PqxdhDeploymentHiddenLayout.splitOutput output).1
            (PqxdhDeploymentHiddenLayout.splitOutput other).2 (PqxdhDeploymentHiddenLayout.splitOutput output).2 before
          rw [PqxdhDeploymentHiddenLayout.join_split, material, PqxdhDeploymentHiddenLayout.join_split] at same
          exact same

section Finish
variable {ι : Type} {base : OracleSpec ι}
variable (world : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (materials : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (firstTable slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (secondTable slot)).1)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
local notation "hiddenHandler" => entryPointFinishHandler
  (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) setup.hmac old setup wire index packet
include materials

/-- Every original hidden Finish query preserves the material/fallback relation. The actual memo origin invariant supplies fallback equality internally, even for an aliased ready reference. -/
theorem entry_fixed_finish_step
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedEntryRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable hiddenHandler query).run first)
      ((entryFixedProbHandler world secondTable hiddenHandler query).run second)
      (fun left right => left.1 = right.1 ∧ FixedEntryRelated left.2 right.2) := by
  rcases query with initial | ⟨owner, oneTime, query | ready⟩
  · cases initial
    change RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) => controllerTail
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail setup index packet)) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) => controllerTail
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail setup index packet)) ()).run second) _
    apply controller_tail_relation world firstTable secondTable _ _ first second related
    exact congrArg (fun state =>
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail setup index packet).run state)
      (entry_tail_eq first.1.1 second.1.1 related.1.1)
  · rcases query with selected | query
    · exact entry_fixed_receive_step world firstTable secondTable materials setup.source setup.hmac selected first second related
    · exact entry_fixed_old_step world firstTable secondTable (old owner oneTime) query first second related
  · let firstPost := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail (P := P) (mlSource := mlSource)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) first.1.1 ready)
      setup wire index owner ready
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac first.1.1.entries ready)
    let secondPost := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail (P := P) (mlSource := mlSource)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) second.1.1 ready)
      setup wire index owner ready
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac second.1.1.entries ready)
    change RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) => controllerTail firstPost) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) => controllerTail secondPost) ()).run second) _
    apply controller_tail_relation world firstTable secondTable firstPost secondPost first second related
    exact (controller_posttail_material setup wire first.1.1 second.1.1 related.1
      related.2.2.1.2.1 index owner ready
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail first.1.1)).trans
      (congrArg (fun state => secondPost.run state) (entry_tail_eq first.1.1 second.1.1 related.1.1))

/-- The complete original hidden Finish client couples its public reply and full controller state for material-equal fixed tables. All prefix, adaptive driver, opening, refusal and installation branches are retained. -/
theorem entry_fixed_finish_relation
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedEntryRelated first second) :
    RelTriple
      ((simulateQ (entryFixedProbHandler world firstTable hiddenHandler)
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run first)
      ((simulateQ (entryFixedProbHandler world secondTable hiddenHandler)
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run second)
      (fun left right => left.1 = right.1 ∧ FixedEntryRelated left.2 right.2) :=
  fixed_controller_run _ _ FixedEntryRelated
    (entry_fixed_finish_step world firstTable secondTable materials old setup wire index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client first second related

end Finish

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.FixedEntryState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.FixedEntryState

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.FixedEntryState excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.FixedEntryRelated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.FixedEntryRelated

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.FixedEntryRelated excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryFixedProbHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryFixedProbHandler

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryFixedProbHandler includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryFixedHandler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_receive_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_receive_step

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_receive_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_relation, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_invariant]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_old_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_old_step

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_old_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.leave_tail_entry_relation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_driver_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_driver_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_driver_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_receive_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_old_step]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_finish_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_finish_step

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_finish_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_posttail_material]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_finish_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_finish_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_finish_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_finish_step]
