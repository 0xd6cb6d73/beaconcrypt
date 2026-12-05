-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditSlotTrace
import BeaconcryptCore.Computational.RegistrationNativeG3MetricCoins

/-! The original receive memo retains complete outputs, including concrete overflow, while fresh atom misses factor into independent material and seed halves. Actual supported memo origins supply the assigned-seed graph internally through cache hits, aliases and subsequent callbacks. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State lookup remember)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf atomMessages receive)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- Every atom reference already received has its actual complete memo entry. This is an internal invariant of the original receive operation. -/
def EntryCoverage (before : State n mlSource KemSK P) : Prop :=
  ∀ reference ∈ before.inFlight, reference.word = .atom →
    ∃ output, before.entries (message reference) = some output

/-- Any actual remembered output covers its own reference and retains all earlier atom entries, including Message aliases. -/
theorem remember_entry_coverage (key : Key) (output : PqxdhServerAuthKeySchedule.Output)
    (before : State n mlSource KemSK P) (covered : EntryCoverage before) :
    EntryCoverage (remember key output before) := by
  intro reference member atom
  change reference ∈ key :: before.inFlight at member
  cases word : key.word with
  | literal value =>
    rcases List.mem_cons.mp member with same | prior
    · subst reference
      rw [word] at atom
      cases atom
    · simpa only [remember, word] using covered reference prior atom
  | atom =>
    by_cases same : message reference = message key
    · exact ⟨output, by simp only [remember, word, same, Function.update_self]⟩
    · rcases List.mem_cons.mp member with equal | prior
      · subst reference
        exact False.elim (same rfl)
      · obtain ⟨old, cached⟩ := covered reference prior atom
        exact ⟨old, by simpa only [remember, word, Function.update_of_ne same] using cached⟩

/-- A fresh original atom miss cannot alias any previously received atom Message. No independence or injectivity of Message bytes is assumed. -/
theorem atom_miss_new_message
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (before : State n mlSource KemSK P) (reference : Key) (atom : reference.word = .atom)
    (covered : EntryCoverage before) (missing : lookup source hmac before.entries reference = none) :
    message reference ∉ atomMessages before.inFlight.reverse := by
  intro member
  obtain ⟨prior, received, found⟩ := List.mem_filterMap.mp member
  cases word : prior.word with
  | literal value => simp only [word, reduceCtorEq] at found
  | atom =>
    have same : message prior = message reference := Option.some.inj (by simpa only [word] using found)
    obtain ⟨output, cached⟩ := covered prior (List.mem_reverse.mp received) word
    simp only [lookup, atom, ← same, cached, reduceCtorEq] at missing

/-- The slot assigned on an original atom miss is exactly the next first-distinct-Message position, with the original concrete fallback on overflow. -/
theorem atom_miss_next_slot
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (before : State n mlSource KemSK P) (reference : Key) (atom : reference.word = .atom)
    (covered : EntryCoverage before) (missing : lookup source hmac before.entries reference = none) :
    slotOf true before reference =
      if room : (atomMessages before.inFlight.reverse).eraseDups.length < n then
        some ⟨(atomMessages before.inFlight.reverse).eraseDups.length, room⟩ else none := by
  have absent := atom_miss_new_message source hmac before reference atom covered missing
  have absentDistinct : message reference ∉ (atomMessages before.inFlight.reverse).eraseDups :=
    fun member => absent (List.mem_eraseDups.mp member)
  simp only [slotOf, atom, List.idxOf_eq_length absentDistinct]

/-- The original admitted receive operation preserves memo coverage on every supported hit, miss and refusal. -/
theorem receive_entry_coverage
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P)
    (result : Bool × State n mlSource KemSK P)
    (covered : EntryCoverage before)
    (reached : result ∈ support ((receive source hmac query).run before)) :
    EntryCoverage result.2 := by
  simp only [receive, StateT.run] at reached
  split at reached
  · cases cached : lookup source hmac before.entries
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
    | some output =>
      simp only [cached, support_pure, Set.mem_singleton_iff] at reached
      cases reached
      exact remember_entry_coverage _ output before covered
    | none =>
      simp only [cached, support_map] at reached
      obtain ⟨output, _, equal⟩ := reached
      cases equal
      exact remember_entry_coverage _ output before covered
  · simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact covered

/-- A fresh atom entry cannot reuse any slot of a previously received atom reference. This follows from the actual memo miss and first-distinct-Message numbering. -/
theorem atom_miss_fresh_slot
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (before : State n mlSource KemSK P) (reference prior : Key)
    (atom : reference.word = .atom) (covered : EntryCoverage before)
    (missing : lookup source hmac before.entries reference = none)
    (received : prior ∈ before.inFlight) (oldAtom : prior.word = .atom)
    (slot : Slot n) (assigned : slotOf true before prior = some slot) :
    slotOf true before reference ≠ some slot := by
  have member : message prior ∈ (atomMessages before.inFlight.reverse).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨prior, List.mem_reverse.mpr received, by simp only [oldAtom]⟩)
  have earlier : (atomMessages before.inFlight.reverse).eraseDups.idxOf (message prior) <
      (atomMessages before.inFlight.reverse).eraseDups.length := List.idxOf_lt_length_iff.mpr member
  have value : slot.val = (atomMessages before.inFlight.reverse).eraseDups.idxOf (message prior) := by
    simp only [slotOf, oldAtom] at assigned
    split at assigned
    · exact (congrArg Fin.val (Option.some.inj assigned)).symm
    · cases assigned
  rw [atom_miss_next_slot source hmac before reference atom covered missing]
  split
  · intro same
    have equal := congrArg Fin.val (Option.some.inj same)
    change (atomMessages before.inFlight.reverse).eraseDups.length = slot.val at equal
    omega
  · exact nofun

/-- The actual complete memo entries use the assigned World seed whenever the original D2 formula has a hidden slot. -/
def EntrySeedsAgree (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (before : State n mlSource KemSK P) : Prop :=
  ∀ reference ∈ before.inFlight, ∀ output, before.entries (message reference) = some output →
    ∀ slot, slotOf true before reference = some slot →
      (PqxdhDeploymentHiddenLayout.splitOutput output).2 = seeds slot

private theorem slot_reference_atom (before : State n mlSource KemSK P) (reference : Key)
    (slot : Slot n) (assigned : slotOf true before reference = some slot) : reference.word = .atom := by
  cases word : reference.word with
  | literal value => simp only [slotOf, word, reduceCtorEq] at assigned
  | atom => rfl

/-- Remembering the same actual output retains the seed graph. The one new local seed association is used only at its actual assigned slot; overflow and literal branches need none. -/
theorem remember_entry_seeds (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (before : State n mlSource KemSK P) (key : Key) (output : PqxdhServerAuthKeySchedule.Output)
    (prior : EntrySeedsAgree seeds before)
    (chosen : ∀ slot, slotOf true before key = some slot →
      (PqxdhDeploymentHiddenLayout.splitOutput output).2 = seeds slot) :
    EntrySeedsAgree seeds (remember key output before) := by
  intro reference member actual cached slot assigned
  have atom := slot_reference_atom (remember key output before) reference slot assigned
  have grown : (remember key output before).inFlight = [key] ++ before.inFlight := rfl
  have current : slotOf true before reference = some slot := by
    change reference ∈ key :: before.inFlight at member
    rcases List.mem_cons.mp member with same | old
    · subst reference
      rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slotOf_install before
        (remember key output before) key [] rfl] at assigned
      exact assigned
    · rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slotOf_grows before
        (remember key output before) reference [key] grown old] at assigned
      exact assigned
  cases word : key.word with
  | literal value =>
    have old : reference ∈ before.inFlight := by
      change reference ∈ key :: before.inFlight at member
      rcases List.mem_cons.mp member with same | old
      · subst reference
        rw [word] at atom
        cases atom
      · exact old
    exact prior reference old actual (by simpa only [remember, word] using cached) slot current
  | atom =>
    by_cases same : message reference = message key
    · have value : output = actual := by
        have equal : some output = some actual := by
          simpa only [remember, word, same, Function.update_self] using cached
        exact Option.some.inj equal
      have selected : slotOf true before key = some slot := by
        simpa only [slotOf, atom, word, same] using current
      simpa only [← value] using chosen slot selected
    · have old : reference ∈ before.inFlight := by
        change reference ∈ key :: before.inFlight at member
        rcases List.mem_cons.mp member with equal | old
        · subst reference
          exact False.elim (same rfl)
        · exact old
      exact prior reference old actual
        (by simpa only [remember, word, Function.update_of_ne same] using cached) slot current

/-- The internal assigned-entry sampler reads the prescribed private seed only at the original D2 slot. Concrete overflow retains the original full draw. -/
noncomputable def assignedEntry (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (before : State n mlSource KemSK P) (reference : Key) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n PqxdhServerAuthKeySchedule.Output :=
  match slotOf true before reference with
  | some slot => (fun material => PqxdhDeploymentHiddenLayout.joinOutput material (seeds slot)) <$>
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins ($ᵗ PqxdhDeploymentHiddenLayout.Material)
  | none => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins ($ᵗ PqxdhServerAuthKeySchedule.Output)

/-- Every supported assigned entry carries precisely its slot's seed, for arbitrary material draws and continuations. -/
theorem assigned_entry_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (before : State n mlSource KemSK P) (reference : Key)
    (slot : Slot n) (assigned : slotOf true before reference = some slot)
    (output : PqxdhServerAuthKeySchedule.Output)
    (reached : output ∈ support (assignedEntry seeds before reference)) :
    (PqxdhDeploymentHiddenLayout.splitOutput output).2 = seeds slot := by
  simp only [assignedEntry, assigned, support_map] at reached
  obtain ⟨material, _, found⟩ := reached
  cases found
  simp only [PqxdhDeploymentHiddenLayout.split_join]

/-- The original admitted receive control flow with only the internal miss sampler replaced by the assigned-entry sampler. -/
noncomputable def receiveAssigned (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec
      (StateT (State n mlSource KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) := fun query before =>
  if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) then
    match lookup source hmac before.entries
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
    | some output => pure (true, remember
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) output before)
    | none => (fun output => (true, remember
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) output before)) <$>
          assignedEntry seeds before (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)
  else pure (false, before)

/-- On its actual cache-miss branch, the assigned receive supplies the new seed association internally and preserves every earlier memo association. Refusals are retained. -/
theorem receive_assigned_miss_seeds (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (prior : EntrySeedsAgree seeds before)
    (missing : lookup source hmac before.entries
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) = none)
    (result : Bool × State n mlSource KemSK P)
    (reached : result ∈ support ((receiveAssigned seeds source hmac query).run before)) :
    EntrySeedsAgree seeds result.2 := by
  simp only [receiveAssigned, StateT.run] at reached
  split at reached
  · simp only [missing, support_map] at reached
    obtain ⟨output, sampled, equal⟩ := reached
    cases equal
    exact remember_entry_seeds seeds before _ output prior
      (fun slot assigned => assigned_entry_seed seeds before _ slot assigned output sampled)
  · simp only [support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact prior

/-- Resampling the seed at an actual cache-miss slot cannot change any earlier entry association: no earlier received atom has that slot. -/
theorem atom_miss_seed_update
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (before : State n mlSource KemSK P) (reference : Key) (atom : reference.word = .atom)
    (covered : EntryCoverage before) (missing : lookup source hmac before.entries reference = none)
    (slot : Slot n) (assigned : slotOf true before reference = some slot)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (seed : PqxdhRecordLiftSeed.Seed)
    (prior : EntrySeedsAgree seeds before) :
    EntrySeedsAgree (Function.update seeds slot seed) before := by
  intro old received output cached oldSlot oldAssigned
  have different : oldSlot ≠ slot := by
    intro same
    subst oldSlot
    exact atom_miss_fresh_slot source hmac before reference old atom covered missing received
      (slot_reference_atom before old slot oldAssigned) slot oldAssigned assigned
  simpa only [Function.update_of_ne different] using prior old received output cached oldSlot oldAssigned

private theorem seed_table_resample {A : Type} (slot : Slot n)
    (next : (Slot n → PqxdhRecordLiftSeed.Seed) → ProbComp A) :
    LazyOracleDiscard.LawEq
      (do let seed ← $ᵗ PqxdhRecordLiftSeed.Seed
          let seeds ← $ᵗ (Slot n → PqxdhRecordLiftSeed.Seed)
          next (Function.update seeds slot seed))
      (do let seeds ← $ᵗ (Slot n → PqxdhRecordLiftSeed.Seed); next seeds) := by
  intro B _ continuation
  let : MeasurableSpace PqxdhRecordLiftSeed.Seed := ⊤
  let : DiscreteMeasurableSpace PqxdhRecordLiftSeed.Seed :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  simp only [bind_assoc]
  exact evalDist_bind_bind_update ($ᵗ PqxdhRecordLiftSeed.Seed)
    ($ᵗ (Slot n → PqxdhRecordLiftSeed.Seed)) SampleableType.evalDist_uniformSample
    SampleableType.evalDist_uniformSample slot (fun seeds => next seeds >>= continuation)

/-- A fresh uniform108 entry and its private slot cell can be drawn together as one independent material and a uniform seed table. The equality retains both the actual entry and the complete table through every continuation. -/
theorem entry_seed_table_split {A : Type} (slot : Slot n)
    (next : PqxdhServerAuthKeySchedule.Output → (Slot n → PqxdhRecordLiftSeed.Seed) → ProbComp A) :
    LazyOracleDiscard.LawEq
      (do
        let output ← $ᵗ PqxdhServerAuthKeySchedule.Output
        let seeds ← $ᵗ (Slot n → PqxdhRecordLiftSeed.Seed)
        next output (Function.update seeds slot (PqxdhDeploymentHiddenLayout.splitOutput output).2))
      (do
        let seeds ← $ᵗ (Slot n → PqxdhRecordLiftSeed.Seed)
        let material ← $ᵗ PqxdhDeploymentHiddenLayout.Material
        next (PqxdhDeploymentHiddenLayout.joinOutput material (seeds slot)) seeds) := by
  have split := PqxdhDeploymentHiddenLayout.uniform_split (fun output => do
    let seeds ← $ᵗ (Slot n → PqxdhRecordLiftSeed.Seed)
    next output (Function.update seeds slot (PqxdhDeploymentHiddenLayout.splitOutput output).2))
  refine split.trans ?_
  have reassigned := LazyOracleDiscard.LawEq.bind
    (LazyOracleDiscard.LawEq.refl ($ᵗ PqxdhDeploymentHiddenLayout.Material)) (fun material =>
      seed_table_resample slot (fun seeds =>
        next (PqxdhDeploymentHiddenLayout.joinOutput material (seeds slot)) seeds))
  have swapped := LazyOracleDiscard.lawEq_swap ($ᵗ PqxdhDeploymentHiddenLayout.Material)
    ($ᵗ (Slot n → PqxdhRecordLiftSeed.Seed))
    (fun material seeds => next (PqxdhDeploymentHiddenLayout.joinOutput material (seeds slot)) seeds)
  refine LazyOracleDiscard.LawEq.trans ?_ swapped
  simpa only [Function.update_self, PqxdhDeploymentHiddenLayout.split_join] using reassigned

private theorem metric_coins_source {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (draw : ProbComp A) (before : PqxdhRecordLiftWorld.State n) :
    (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
      (simulateQ PqxdhRecordLiftInterface.effectLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins draw))).run
          (RegistrationNativeG3MetricWorld.mask before) =
      (fun answer => (answer, RegistrationNativeG3MetricWorld.mask before)) <$> draw :=
  RegistrationNativeG3MetricCoins.program_source setup codec route draw before

/-- The actual receive leaf factors to its literal sampler while retaining the complete semantic World; only the existing accounting projection is applied. -/
theorem receive_metric_source {ι Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (world : PqxdhRecordLiftWorld.State n) :
    (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
      (simulateQ PqxdhRecordLiftInterface.effectLift ((receive source hmac query).run before))).run
          (RegistrationNativeG3MetricWorld.mask world) =
      if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) then
        match lookup source hmac before.entries
            (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
        | some output => pure ((true, remember
            (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) output before),
              RegistrationNativeG3MetricWorld.mask world)
        | none => (fun output => ((true, remember
            (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) output before),
              RegistrationNativeG3MetricWorld.mask world)) <$> ($ᵗ PqxdhServerAuthKeySchedule.Output)
      else pure ((false, before), RegistrationNativeG3MetricWorld.mask world) := by
  have actual : (receive source hmac query).run before =
      (if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) then
        match lookup source hmac before.entries
            (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
        | some output => pure (true, remember
            (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) output before)
        | none => (fun output => (true, remember
            (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) output before)) <$>
              RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins ($ᵗ PqxdhServerAuthKeySchedule.Output)
      else pure (false, before)) := rfl
  rw [actual]
  split
  · cases cached : lookup source hmac before.entries
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
    | some output => simp only [simulateQ_pure, StateT.run_pure]
    | none =>
      simp only [simulateQ_map, StateT.run_map, metric_coins_source, Functor.map_map]
  · simp only [simulateQ_pure, StateT.run_pure]

/-- On an actual admitted cache miss, the complete original uniform entry has independent material44 and seed64, through every continuation and with the same semantic World. -/
theorem receive_metric_split {ι Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (world : PqxdhRecordLiftWorld.State n)
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1))
    (missing : lookup source hmac before.entries
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) = none) :
    LazyOracleDiscard.LawEq
      ((simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
        (simulateQ PqxdhRecordLiftInterface.effectLift ((receive source hmac query).run before))).run
          (RegistrationNativeG3MetricWorld.mask world))
      (do
        let material ← $ᵗ PqxdhDeploymentHiddenLayout.Material
        let seed ← $ᵗ PqxdhRecordLiftSeed.Seed
        pure ((true, remember (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)
          (PqxdhDeploymentHiddenLayout.joinOutput material seed) before), RegistrationNativeG3MetricWorld.mask world)) := by
  rw [receive_metric_source, ite_eq_left admitted, missing]
  simpa only [bind_pure_comp] using PqxdhDeploymentHiddenLayout.uniform_split
    (fun output => pure ((true, remember
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) output before),
        RegistrationNativeG3MetricWorld.mask world))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryCoverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryCoverage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryCoverage excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_coverage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_coverage excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_new_message' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_new_message

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_new_message excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_next_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_next_slot

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_next_slot includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_new_message]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_entry_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_entry_coverage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_entry_coverage includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_coverage]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_fresh_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_fresh_slot

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_fresh_slot includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_next_slot]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntrySeedsAgree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntrySeedsAgree

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntrySeedsAgree excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_seeds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_seeds

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_seeds includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slotOf_install]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assignedEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assignedEntry

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assignedEntry includes [BeaconcryptCore.Computational.PqxdhDeploymentHiddenLayout.joinOutput]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assigned_entry_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assigned_entry_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assigned_entry_seed includes [BeaconcryptCore.Computational.PqxdhDeploymentHiddenLayout.split_join]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receiveAssigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receiveAssigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receiveAssigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assignedEntry]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_assigned_miss_seeds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_assigned_miss_seeds

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_assigned_miss_seeds includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assigned_entry_seed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_seeds]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_metric_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_metric_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_metric_source includes [BeaconcryptCore.Computational.RegistrationNativeG3MetricCoins.program_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_metric_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_metric_split

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_metric_split includes [BeaconcryptCore.Computational.PqxdhDeploymentHiddenLayout.uniform_split]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_seed_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_seed_update

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_seed_update includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_fresh_slot]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_seed_table_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_seed_table_split

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_seed_table_split includes [BeaconcryptCore.Computational.PqxdhDeploymentHiddenLayout.uniform_split]
