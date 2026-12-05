-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditEntryPointWhole

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! The fixed table interpretation retains the actual first-touch allocator and full concrete overflow draw. It connects the complete client table law to the original memo and installation callbacks without an external capacity or source certificate. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec EnvEffects coinLift)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
variable {n : Nat}

/-- The actual fixed full-output service beside the complete original World, including its unchanged concrete overflow draw. -/
noncomputable def entryWorldFixed (outputs : RegistrationNativeG3FirstTouch.Table n) :
    QueryImpl (EntryWorldPointSpec n) (StateT (RegistrationNativeG3FirstTouch.Alloc n) (OracleComp (WorldSpec n)))
  | .inl query => StateT.lift (OracleComp.lift ((WorldSpec n).query query))
  | .inr point => fun before => simulateQ coinLift ((RegistrationNativeG3FirstTouch.fixed outputs (.inr point)).run before)

/-- The same fixed full-output service on the original restricted entry-effects interface. -/
noncomputable def entryPointFixed (outputs : RegistrationNativeG3FirstTouch.Table n) :
    QueryImpl (EntryPointSpec n) (StateT (RegistrationNativeG3FirstTouch.Alloc n)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n))
  | .inl query => StateT.lift (OracleComp.lift ((EnvEffects n).query query))
  | .inr point => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal
      (RegistrationNativeG3FirstTouch.fixed outputs (.inr point))

/-- The fixed named-entry interpreter retains the full original state next to the complete allocator. -/
noncomputable def entryFixedHandler {ι S : Type} {spec : OracleSpec ι}
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n)))) :
    QueryImpl spec (StateT (S × RegistrationNativeG3FirstTouch.Alloc n)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (entryPointFixed outputs) ((impl query).run before.1)).run before.2

/-- The original receive controller under the fixed service; only its actual named miss is answered from the table. -/
noncomputable def entryReceiveFixed {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec
      (StateT (State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) :=
  entryFixedHandler outputs (entryReceivePoint source hmac)

section Receive
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (lookup remember)
variable {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- The internal fixed-table allocator is precisely the original D2 chronology; both directions of the outer memo coverage remain explicit. -/
def EntryFixedInvariant (before : State n mlSource KemSK P)
    (alloc : RegistrationNativeG3FirstTouch.Alloc n) : Prop :=
  EntryCoverage before ∧ EntryMemoSupported before ∧ alloc = pointAlloc (entryPoints before)

private theorem fixed_post_allocator (outputs : RegistrationNativeG3FirstTouch.Table n)
    (point : Pqxdh.Bytes) (alloc : RegistrationNativeG3FirstTouch.Alloc n)
    (result : PqxdhServerAuthKeySchedule.Output × RegistrationNativeG3FirstTouch.Alloc n)
    (reached : result ∈ support ((RegistrationNativeG3FirstTouch.fixed outputs (.inr point)).run alloc)) :
    result.2 = (RegistrationNativeG3FirstTouch.take point alloc).2 := by
  rw [RegistrationNativeG3FirstTouch.fixed_point] at reached
  cases chosen : RegistrationNativeG3FirstTouch.take point alloc with
  | mk selected after =>
    cases selected with
    | some slot =>
      simp only [chosen, support_pure, Set.mem_singleton_iff] at reached
      cases reached
      rfl
    | none =>
      simp only [chosen, support_map] at reached
      obtain ⟨output, _, equal⟩ := reached
      cases equal
      rfl

private theorem fixed_point_body
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) : (entryReceivePoint source hmac query).run before =
    if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) then
      match lookup source hmac before.entries
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
      | some output => pure (true, remember
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) output before)
      | none => (fun output => (true, remember
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) output before)) <$>
          OracleComp.lift ((EntryPointSpec n).query
            (.inr (message (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)).toList))
    else pure (false, before) := rfl

/-- The fixed service preserves every actual receive branch, including the full concrete fallback draw and the original remembered output. -/
theorem entry_receive_fixed_body (outputs : RegistrationNativeG3FirstTouch.Table n)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (alloc : RegistrationNativeG3FirstTouch.Alloc n) :
    (entryReceiveFixed outputs source hmac query).run (before, alloc) =
    if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) then
      match lookup source hmac before.entries
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
      | some output => pure (true, (remember
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) output before, alloc))
      | none => (fun result => (true, (remember
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) result.1 before, result.2))) <$>
          RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins
            ((RegistrationNativeG3FirstTouch.fixed outputs
              (.inr (message (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)).toList)).run alloc)
    else pure (false, (before, alloc)) := by
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (entryPointFixed outputs) ((entryReceivePoint source hmac query).run before)).run alloc = _
  rw [fixed_point_body]
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1)
  · rw [ite_eq_left admitted, ite_eq_left admitted]
    cases cached : lookup source hmac before.entries
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
    | some output => rfl
    | none =>
      simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, entryPointFixed,
        Functor.map_map]
      rfl
  · rw [ite_eq_right admitted, ite_eq_right admitted]
    rfl

/-- Every supported fixed-table receive result preserves the actual memo origins and exact complete D2 allocator. A full table still retains its concrete overflow output in the outer memo. -/
theorem entry_receive_fixed_invariant (outputs : RegistrationNativeG3FirstTouch.Table n)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (alloc : RegistrationNativeG3FirstTouch.Alloc n)
    (holds : EntryFixedInvariant before alloc)
    (result : Bool × (State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryReceiveFixed outputs source hmac query).run (before, alloc))) :
    EntryFixedInvariant result.2.1 result.2.2 := by
  rcases holds with ⟨covered, supported, allocated⟩
  subst alloc
  rw [entry_receive_fixed_body] at reached
  split at reached
  · cases cached : lookup source hmac before.entries
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
    | some output =>
      simp only [cached, support_pure, Set.mem_singleton_iff] at reached
      cases reached
      refine ⟨remember_entry_coverage _ output before covered,
        remember_memo_supported _ output before supported, ?_⟩
      rw [entry_points_remember_hit source hmac before supported _ output cached]
    | none =>
      simp only [cached, support_map] at reached
      obtain ⟨draw, drawSupport, equal⟩ := reached
      cases equal
      have original := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_coins_support
        _ draw drawSupport
      have postAlloc := fixed_post_allocator outputs _ _ draw original
      have atom : (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2).word = .atom := by
        cases word : (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2).word with
        | literal value => simp only [lookup, word, reduceCtorEq] at cached
        | atom => rfl
      rw [entry_miss_allocator source hmac before _ atom covered cached draw.1] at postAlloc
      exact ⟨remember_entry_coverage _ draw.1 before covered,
        remember_memo_supported _ draw.1 before supported, postAlloc⟩
  · simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact ⟨covered, supported, rfl⟩

/-- The actual cold memo establishes the fixed-table invariant with the empty allocator, independently of surrounding entry fields. -/
theorem entry_fixed_invariant_initial (before : State n mlSource KemSK P) :
    EntryFixedInvariant {before with entries := fun _ => none, inFlight := []}
      PqxdhRegistrationJointKemSecondEntry.emptyAlloc := by
  refine ⟨?_, ?_, rfl⟩
  · intro reference received
    cases received
  · intro point output found
    cases found

private theorem fixed_selected_output (outputs : RegistrationNativeG3FirstTouch.Table n)
    (point : Pqxdh.Bytes) (alloc : RegistrationNativeG3FirstTouch.Alloc n)
    (result : PqxdhServerAuthKeySchedule.Output × RegistrationNativeG3FirstTouch.Alloc n)
    (reached : result ∈ support ((RegistrationNativeG3FirstTouch.fixed outputs (.inr point)).run alloc))
    (slot : PqxdhRecordLiftInterface.Slot n)
    (selected : (RegistrationNativeG3FirstTouch.take point alloc).1 = some slot) :
    result.1 = outputs slot := by
  change result ∈ support (match (RegistrationNativeG3FirstTouch.take point alloc).1 with
    | some index => pure (outputs index, (RegistrationNativeG3FirstTouch.take point alloc).2)
    | none => (fun output => (output, (RegistrationNativeG3FirstTouch.take point alloc).2)) <$>
        ($ᵗ PqxdhServerAuthKeySchedule.Output)) at reached
  rw [selected] at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  exact congrArg Prod.fst reached

private theorem cached_entry_seed (seeds : PqxdhRecordLiftInterface.Slot n → PqxdhRecordLiftSeed.Seed)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (before : State n mlSource KemSK P) (prior : EntrySeedsAgree seeds before)
    (supported : EntryMemoSupported before) (reference : Key) (output : PqxdhServerAuthKeySchedule.Output)
    (cached : lookup source hmac before.entries reference = some output)
    (slot : PqxdhRecordLiftInterface.Slot n)
    (assigned : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true before reference = some slot) :
    (PqxdhDeploymentHiddenLayout.splitOutput output).2 = seeds slot := by
  cases word : reference.word with
  | literal value =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf, word,
      reduceCtorEq] at assigned
  | atom =>
    have stored : before.entries (message reference) = some output := by
      simpa only [lookup, word] using cached
    obtain ⟨received, member, atom, same⟩ := supported _ output stored
    apply prior received member output (by simpa only [same] using stored) slot
    simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf,
      atom, word, same] using assigned

/-- The fixed table supplies every assigned seed internally on actual misses and preserves the seed graph on aliased hits. Concrete fallback and refusal branches require no seed association. -/
theorem entry_receive_fixed_seeds (outputs : RegistrationNativeG3FirstTouch.Table n)
    (seeds : PqxdhRecordLiftInterface.Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (alloc : RegistrationNativeG3FirstTouch.Alloc n)
    (holds : EntryFixedInvariant before alloc) (prior : EntrySeedsAgree seeds before)
    (result : Bool × (State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryReceiveFixed outputs source hmac query).run (before, alloc))) :
    EntrySeedsAgree seeds result.2.1 := by
  rcases holds with ⟨covered, supported, allocated⟩
  subst alloc
  rw [entry_receive_fixed_body] at reached
  split at reached
  · cases cached : lookup source hmac before.entries
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
    | some output =>
      simp only [cached, support_pure, Set.mem_singleton_iff] at reached
      cases reached
      exact remember_entry_seeds seeds before _ output prior
        (cached_entry_seed seeds source hmac before prior supported _ output cached)
    | none =>
      simp only [cached, support_map] at reached
      obtain ⟨draw, drawSupport, equal⟩ := reached
      cases equal
      have original := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_coins_support
        _ draw drawSupport
      have atom : (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2).word = .atom := by
        cases word : (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2).word with
        | literal value => simp only [lookup, word, reduceCtorEq] at cached
        | atom => rfl
      apply remember_entry_seeds seeds before _ draw.1 prior
      intro slot assigned
      have chosen := congrArg Prod.fst (entry_miss_allocator source hmac before _ atom covered cached draw.1)
      rw [assigned] at chosen
      rw [fixed_selected_output outputs _ _ draw original slot chosen]
      exact table slot
  · simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact prior

private theorem fixed_coin_body (outputs : RegistrationNativeG3FirstTouch.Table n)
    (point : Pqxdh.Bytes) (alloc : RegistrationNativeG3FirstTouch.Alloc n) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins (n := n)
      ((RegistrationNativeG3FirstTouch.fixed outputs (.inr point)).run alloc) =
    match RegistrationNativeG3FirstTouch.take point alloc with
    | (some slot, after) => pure (outputs slot, after)
    | (none, after) => (fun output => (output, after)) <$>
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins (n := n)
          ($ᵗ PqxdhServerAuthKeySchedule.Output) := by
  rw [RegistrationNativeG3FirstTouch.fixed_point]
  cases chosen : RegistrationNativeG3FirstTouch.take point alloc with
  | mk selected after =>
    cases selected with
    | some slot => rfl
    | none =>
      exact simulateQ_map RegistrationWorldCoinCompiler.envCoin _ _

open OracleComp.ProgramLogic.Relational

/-- Fixed tables with the same material couple the complete original receive states. Assigned cells may differ in their unused seeds; actual overflow uses the same full concrete draw, and the original memo suppresses later repeats. -/
theorem entry_receive_fixed_relation {World : Type}
    (impl : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (materials : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (firstTable slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (secondTable slot)).1)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (first second : State n mlSource KemSK P) (alloc : RegistrationNativeG3FirstTouch.Alloc n)
    (related : EntryMemoRelation first second) (holds : EntryFixedInvariant first alloc) (world : World) :
    RelTriple
      ((simulateQ impl ((entryReceiveFixed firstTable source hmac query).run (first, alloc))).run world)
      ((simulateQ impl ((entryReceiveFixed secondTable source hmac query).run (second, alloc))).run world)
      (fun left right => left.1.1 = right.1.1 ∧ EntryMemoRelation left.1.2.1 right.1.2.1 ∧
        left.1.2.2 = right.1.2.2 ∧ left.2 = right.2) := by
  rcases holds with ⟨covered, supported, allocated⟩
  subst alloc
  let key := RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1)
  · simp only [entry_receive_fixed_body, admitted, reduceIte]
    cases cached : lookup source hmac first.entries key with
    | some output =>
      obtain ⟨other, secondCached, material⟩ := entry_lookup_pair source hmac first second related.1 key output cached
      have fallback : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true first key = none →
          output = other := by
        intro concrete
        have equal := supported_fallback_lookup source hmac first second related supported key concrete
        exact Option.some.inj (by simpa only [cached, secondCached] using equal)
      simp only [show lookup source hmac second.entries
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) = some other from secondCached,
        simulateQ_pure]
      exact relTriple_pure_pure ⟨rfl,
        remember_entry_relation first second related key output other material fallback, rfl, rfl⟩
    | none =>
      have secondMissing := (entry_lookup_none source hmac first second related.1 key).mp cached
      simp only [show lookup source hmac second.entries
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) = none from secondMissing,
        simulateQ_map, StateT.run_map]
      have atom : key.word = .atom := by
        cases word : key.word with
        | literal value => simp only [lookup, word, reduceCtorEq] at cached
        | atom => rfl
      have chosen := congrArg Prod.fst
        (entry_miss_allocator source hmac first key atom covered cached ((PqxdhDeploymentHiddenLayout.joinOutput
          (List.Vector.replicate 32 0, List.Vector.replicate 12 0)
          (List.Vector.replicate 32 0, List.Vector.replicate 32 0))))
      cases allocated : RegistrationNativeG3FirstTouch.take
          (message (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)).toList
          (pointAlloc (n := n) (entryPoints first)) with
      | mk selected after =>
        cases selected with
        | some slot =>
          have assigned : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true first key =
              some slot := by simpa only [key, allocated] using chosen.symm
          simp only [fixed_coin_body, allocated, simulateQ_pure, StateT.run_pure, map_pure]
          exact relTriple_pure_pure ⟨rfl,
            remember_entry_relation first second related key (firstTable slot) (secondTable slot) (materials slot)
              (fun fallback => by rw [assigned] at fallback; cases fallback), rfl, rfl⟩
        | none =>
          simp only [fixed_coin_body, allocated, simulateQ_map, StateT.run_map, Functor.map_map]
          apply PqxdhServerAuthEntryFactor.relTriple_map_same
          intro result _
          exact ⟨rfl,
            remember_entry_relation first second related key result.1 result.1 rfl (fun _ => rfl), rfl, rfl⟩
  · simp only [entry_receive_fixed_body, admitted, reduceIte, simulateQ_pure]
    exact relTriple_pure_pure ⟨rfl, related, rfl, rfl⟩

end Receive

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldFixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldFixed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldFixed includes [BeaconcryptCore.Computational.RegistrationNativeG3FirstTouch.fixed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFixed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFixed includes [BeaconcryptCore.Computational.RegistrationNativeG3FirstTouch.fixed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryFixedHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryFixedHandler

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryFixedHandler includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFixed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryReceiveFixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryReceiveFixed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryReceiveFixed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryFixedHandler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryFixedInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryFixedInvariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryFixedInvariant excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_body

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_body includes [simulateQ_map]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_miss_allocator]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_invariant_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_invariant_initial

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_invariant_initial excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_seeds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_seeds

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_seeds includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_seeds]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_relation]
