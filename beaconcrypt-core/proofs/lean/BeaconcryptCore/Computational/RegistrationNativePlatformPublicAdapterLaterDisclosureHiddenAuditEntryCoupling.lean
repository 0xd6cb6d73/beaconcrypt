-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditEntryRelation

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! Internal entry coupling retains complete concrete fallback outputs, while only hidden-slot unused seeds may differ. The original memo and D2 assignment derive each local preservation condition. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State lookup remember)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- The actual internal memo relation shares material everywhere and full outputs at all received atom references whose D2 position uses the concrete fallback. -/
def EntryMemoRelation (first second : State n mlSource KemSK P) : Prop :=
  EntryMaterialEq first second ∧
    ∀ reference ∈ first.inFlight, reference.word = .atom → slotOf true first reference = none →
      first.entries (message reference) = second.entries (message reference)

/-- The original lookup at a received fallback reference returns the same complete output; literal entries are computed from the same source directly. -/
theorem entry_fallback_lookup
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (first second : State n mlSource KemSK P) (related : EntryMemoRelation first second)
    (reference : Key) (received : reference ∈ first.inFlight)
    (fallback : slotOf true first reference = none) :
    lookup source hmac first.entries reference = lookup source hmac second.entries reference := by
  cases word : reference.word with
  | literal value => simp only [lookup, word]
  | atom => simpa only [lookup, word] using related.2 reference received word fallback

/-- Remembering the same material preserves the relation when the actual concrete fallback retains the same full output. Existing D2 labels remain stable under the original in-flight update. -/
theorem remember_entry_relation
    (first second : State n mlSource KemSK P) (related : EntryMemoRelation first second)
    (key : Key) (firstOutput secondOutput : PqxdhServerAuthKeySchedule.Output)
    (material : (PqxdhDeploymentHiddenLayout.splitOutput firstOutput).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput secondOutput).1)
    (fallback : slotOf true first key = none → firstOutput = secondOutput) :
    EntryMemoRelation (remember key firstOutput first) (remember key secondOutput second) := by
  refine ⟨remember_entry_material key first second related.1 firstOutput secondOutput material, ?_⟩
  intro reference received atom concrete
  have current : slotOf true first reference = none := by
    change reference ∈ key :: first.inFlight at received
    rcases List.mem_cons.mp received with same | prior
    · subst reference
      rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slotOf_install first
        (remember key firstOutput first) key [] rfl] at concrete
      exact concrete
    · rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slotOf_grows first
        (remember key firstOutput first) reference [key] rfl prior] at concrete
      exact concrete
  cases word : key.word with
  | literal value =>
    have prior : reference ∈ first.inFlight := by
      change reference ∈ key :: first.inFlight at received
      rcases List.mem_cons.mp received with same | prior
      · subst reference
        rw [word] at atom
        cases atom
      · exact prior
    simpa only [remember, word] using related.2 reference prior atom current
  | atom =>
    by_cases same : message reference = message key
    · have selected : slotOf true first key = none := by
        simpa only [slotOf, word, atom, same] using current
      simp only [remember, word, same, Function.update_self, fallback selected]
    · have prior : reference ∈ first.inFlight := by
        change reference ∈ key :: first.inFlight at received
        rcases List.mem_cons.mp received with equal | prior
        · subst reference
          exact False.elim (same rfl)
        · exact prior
      simpa only [remember, word, Function.update_of_ne same] using related.2 reference prior atom current

/-- Every stored atom entry has an actual received reference carrying that Message. This is the converse of memo coverage and is preserved by the original memo update. -/
def EntryMemoSupported (before : State n mlSource KemSK P) : Prop :=
  ∀ point output, before.entries point = some output →
    ∃ reference ∈ before.inFlight, reference.word = .atom ∧ message reference = point

/-- The actual memo update supplies its new reference and retains all earlier memo origins, including Message aliases. -/
theorem remember_memo_supported (key : Key) (output : PqxdhServerAuthKeySchedule.Output)
    (before : State n mlSource KemSK P) (prior : EntryMemoSupported before) :
    EntryMemoSupported (remember key output before) := by
  intro point actual found
  cases word : key.word with
  | literal value =>
    have old : before.entries point = some actual := by simpa only [remember, word] using found
    obtain ⟨reference, received, atom, same⟩ := prior point actual old
    exact ⟨reference, List.mem_cons_of_mem key received, atom, same⟩
  | atom =>
    by_cases same : point = message key
    · exact ⟨key, List.mem_cons_self, word, same.symm⟩
    · have old : before.entries point = some actual := by
        simpa only [remember, word, Function.update_of_ne same] using found
      obtain ⟨reference, received, atom, value⟩ := prior point actual old
      exact ⟨reference, List.mem_cons_of_mem key received, atom, value⟩

/-- The internally supported memo supplies full concrete fallback equality even for a newly queried Key aliasing an earlier Message. -/
theorem supported_fallback_lookup
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (first second : State n mlSource KemSK P) (related : EntryMemoRelation first second)
    (supported : EntryMemoSupported first) (reference : Key) (fallback : slotOf true first reference = none) :
    lookup source hmac first.entries reference = lookup source hmac second.entries reference := by
  cases word : reference.word with
  | literal value => simp only [lookup, word]
  | atom =>
    cases cached : first.entries (message reference) with
    | none =>
      have missing : lookup source hmac first.entries reference = none := by simp only [lookup, word, cached]
      rw [missing, (entry_lookup_none source hmac first second related.1 reference).mp missing]
    | some output =>
      obtain ⟨prior, received, atom, same⟩ := supported (message reference) output cached
      have selected : slotOf true first prior = none := by
        simpa only [slotOf, atom, word, same] using fallback
      have equal := related.2 prior received atom selected
      simpa only [lookup, word, same] using equal

/-- Every supported original receive result retains actual memo origins, on cache hits, full-output misses and refused requests. -/
theorem receive_memo_supported
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (prior : EntryMemoSupported before)
    (result : Bool × State n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive source hmac query).run before)) :
    EntryMemoSupported result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive, StateT.run] at reached
  split at reached
  · cases cached : lookup source hmac before.entries
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
    | some output =>
      simp only [cached, support_pure, Set.mem_singleton_iff] at reached
      cases reached
      exact remember_memo_supported _ output before prior
    | none =>
      simp only [cached, support_map] at reached
      obtain ⟨output, _, equal⟩ := reached
      cases equal
      exact remember_memo_supported _ output before prior
  · simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact prior

/-- The original admitted receive operations couple their full memo states through arbitrary shared World interpretation. Each miss retains one actual full Output draw, including overflow; all cache aliases and refusals are preserved. -/
theorem receive_entry_relation {World : Type}
    (impl : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (first second : State n mlSource KemSK P) (related : EntryMemoRelation first second)
    (supported : EntryMemoSupported first) (world : World) :
    RelTriple
      ((simulateQ impl ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive source hmac query).run first)).run world)
      ((simulateQ impl ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive source hmac query).run second)).run world)
      (fun left right => left.1.1 = right.1.1 ∧ EntryMemoRelation left.1.2 right.1.2 ∧ left.2 = right.2) := by
  let key := RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1)
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive, StateT.run, admitted, reduceIte]
    cases cached : lookup source hmac first.entries key with
    | some output =>
      obtain ⟨other, secondCached, material⟩ := entry_lookup_pair source hmac first second related.1 key output cached
      have fallback : slotOf true first key = none → output = other := by
        intro concrete
        have equal := supported_fallback_lookup source hmac first second related supported key concrete
        exact Option.some.inj (by simpa only [cached, secondCached] using equal)
      simp only [show lookup source hmac second.entries (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) = some other from secondCached,
        simulateQ_pure]
      exact relTriple_pure_pure ⟨rfl, remember_entry_relation first second related key output other material fallback, rfl⟩
    | none =>
      have secondMissing := (entry_lookup_none source hmac first second related.1 key).mp cached
      simp only [show lookup source hmac second.entries (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) = none from secondMissing,
        simulateQ_map]
      change RelTriple
        (((fun output => (true, remember key output first)) <$>
          simulateQ impl (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins
            ($ᵗ PqxdhServerAuthKeySchedule.Output))).run world)
        (((fun output => (true, remember key output second)) <$>
          simulateQ impl (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins
            ($ᵗ PqxdhServerAuthKeySchedule.Output))).run world) _
      simp only [StateT.run_map]
      apply PqxdhServerAuthEntryFactor.relTriple_map_same
      intro result _
      exact ⟨rfl, remember_entry_relation first second related key result.1 result.1 rfl (fun _ => rfl), rfl⟩
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive, StateT.run, admitted, reduceIte,
      simulateQ_pure]
    exact relTriple_pure_pure ⟨rfl, related, rfl⟩

section Server
open BeaconcryptCore.Refinement
variable {E : Type} [primitive : AdapterSealPrimitive.Operations]

/-- The actual hidden Server callback has the same complete free program under the internal memo relation, including concrete overflow and missing entries. -/
theorem hidden_server_entry_relation
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (first second : State n mlSource KemSK P) (related : EntryMemoRelation first second)
    (control : pqxdh.ServerState) (reference : Key) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) (received : reference ∈ first.inFlight) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
      (slotOf true) source view failure allocation erased helper sign writer hmac first control reference initial).run before =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
        (slotOf true) source view failure allocation erased helper sign writer hmac second control reference initial).run before := by
  have sharedSlot := entry_slot_eq first second related.1 true reference
  cases assigned : slotOf true first reference with
  | none =>
    have full := entry_fallback_lookup source hmac first second related reference received assigned
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service,
      full, sharedSlot]
  | some slot =>
    cases cached : lookup source hmac first.entries reference with
    | none =>
      have missing := entry_lookup_none source hmac first second related.1 reference
      have secondMissing := missing.mp cached
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service,
        cached, secondMissing]
    | some output =>
      obtain ⟨other, secondCached, material⟩ := entry_lookup_pair source hmac first second related.1 reference output cached
      exact hidden_server_callback_material source view failure allocation erased helper sign writer hmac first second
        control reference initial before output other slot cached secondCached assigned (sharedSlot ▸ assigned) material

end Server

/-- Actual tail restoration preserves concrete fallback equality as well as shared material; private entries and in-flight references remain attached to their own side. -/
theorem leave_tail_entry_relation (first second : State n mlSource KemSK P) (related : EntryMemoRelation first second)
    (value : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    EntryMemoRelation
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens first value)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens second value) := by
  refine ⟨leave_tail_entry_material first second related.1 value, ?_⟩
  exact related.2

/-- The actual entry-fed hidden Beacon post callback agrees for related memos, including full-output concrete fallback. Only its actual received-reference cut is local. -/
theorem hidden_beacon_entry_relation {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (first second : State n mlSource KemSK P) (related : EntryMemoRelation first second)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
    (received : ready.reference ∈ first.inFlight) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail (slotOf true first ready.reference)
      setup wire index owner (.ok (some ready))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac first.entries (.ok (some ready)))).run before =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail (slotOf true second ready.reference)
        setup wire index owner (.ok (some ready))
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac second.entries (.ok (some ready)))).run before := by
  have sharedSlot := entry_slot_eq first second related.1 true ready.reference
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf]
  cases assigned : slotOf true first ready.reference with
  | none =>
    have full := entry_fallback_lookup setup.source setup.hmac first second related ready.reference received assigned
    rw [full, ← sharedSlot, assigned]
  | some slot =>
    have secondSlot : slotOf true second ready.reference = some slot := sharedSlot ▸ assigned
    rw [secondSlot]
    cases cached : lookup setup.source setup.hmac first.entries ready.reference with
    | none =>
      have missing := entry_lookup_none setup.source setup.hmac first second related.1 ready.reference
      rw [missing.mp cached]
    | some output =>
      obtain ⟨other, secondCached, material⟩ := entry_lookup_pair setup.source setup.hmac first second related.1 ready.reference output cached
      rw [secondCached]
      have same := hidden_beacon_posttail_material slot setup wire index owner (.ok (some ready))
        (PqxdhDeploymentHiddenLayout.splitOutput output).1
        (PqxdhDeploymentHiddenLayout.splitOutput other).2 (PqxdhDeploymentHiddenLayout.splitOutput output).2 before
      rw [PqxdhDeploymentHiddenLayout.join_split, material, PqxdhDeploymentHiddenLayout.join_split] at same
      exact same

/-- The actual ready branch of the hidden Finish handler couples its complete entry states and public reply through arbitrary shared World interpretation. Each private memo survives its own tail restoration. -/
theorem hidden_finish_ready_relation {I World : Type} {base : OracleSpec I}
    (impl : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) (StateT World ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (first second : State n mlSource KemSK P) (related : EntryMemoRelation first second)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (received : ready.reference ∈ first.inFlight) (world : World) :
    RelTriple
      ((simulateQ impl ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
        (slotOf true) setup.hmac old setup wire index packet (.inr (owner, oneTime, .inr (.ok (some ready))))).run first)).run world)
      ((simulateQ impl ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
        (slotOf true) setup.hmac old setup wire index packet (.inr (owner, oneTime, .inr (.ok (some ready))))).run second)).run world)
      (fun left right => left.1.1 = right.1.1 ∧ EntryMemoRelation left.1.2 right.1.2 ∧ left.2 = right.2) := by
  have actual := hidden_beacon_entry_relation setup wire first second related index owner ready
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail first) received
  have tails := entry_tail_eq first second related.1
  change RelTriple
    ((simulateQ impl ((fun result => (result.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens first result.2)) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail (slotOf true first ready.reference)
          setup wire index owner (.ok (some ready))
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac first.entries (.ok (some ready)))).run
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail first))).run world)
    ((simulateQ impl ((fun result => (result.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens second result.2)) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail (slotOf true second ready.reference)
          setup wire index owner (.ok (some ready))
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac second.entries (.ok (some ready)))).run
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail second))).run world) _
  rw [← tails, ← actual]
  simp only [simulateQ_map, StateT.run_map]
  apply PqxdhServerAuthEntryFactor.relTriple_map_same
  intro result _
  exact ⟨rfl, leave_tail_entry_relation first second related result.1.2, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryMemoRelation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryMemoRelation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryMemoRelation excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fallback_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fallback_lookup

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fallback_lookup excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_material]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_entry_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_entry_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_entry_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_callback_material]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.leave_tail_entry_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.leave_tail_entry_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.leave_tail_entry_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.leave_tail_entry_material]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_entry_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_entry_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_entry_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_posttail_material]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryMemoSupported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryMemoSupported

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryMemoSupported excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_memo_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_memo_supported

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_memo_supported excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.supported_fallback_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.supported_fallback_lookup

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.supported_fallback_lookup includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_lookup_none]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_memo_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_memo_supported

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_memo_supported includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_memo_supported]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_entry_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_entry_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_entry_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_relation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_finish_ready_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_finish_ready_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_finish_ready_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_beacon_entry_relation]
