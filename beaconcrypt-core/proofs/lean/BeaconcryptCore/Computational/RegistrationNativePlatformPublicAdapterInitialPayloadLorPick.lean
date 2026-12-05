-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadEvents
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates

/-! Public target picker and per-target events for the initial-payload left-or-right endpoint. The picker `pick` reads only the frozen public challenge target (`PublicTarget`: the challenged session handle, the token presence bit and the public pre-Build transcript), never the private trace. On the public designation prefix of that transcript it takes the raw bytes of the accept that returned the challenged session, reads its Phase 1 candidate with the ledger codec of the wire, verifies it to an identity and key tuple, and chooses as owner coordinate the smallest created owner whose published bundle carries the accepted identity field and PQ key (the Server-peer branch of `PqxdhDeploymentTranscript.designate`). Its accept coordinate is the shared parsed-accept ordinal `TargetCoordinates.parsedOrdinal` of the challenged session, not the session handle: it counts earlier accepts whose init bytes parse, which is the counter the KEM-early selection of the frontend compares (`parsedAccepts`). Both coordinates must lie in the budgeted target domain `Fin budget.accept × Fin budget.capacity`.

`broadEvent w bit` is the existing guessing event (for `w = true`) or eligibility event (for `w = false`); `targetEvent t w bit` restricts it to runs whose challenge is not a changed-prekey origin exception and whose picked target is `t`. The per-target events are below the broad event, pairwise disjoint, and cover the broad event outside the origin exception whenever the transcript respects the accept and creation budgets (`targetEvent_cover`, from `pick_some`). The accept coordinate is the parsed ordinal (`pick_parsed`), and therefore the ordinal of the tracked public scanner `firstAccept` (`pick_firstAccept`); the owner coordinate is the smallest publishing created owner (`pick_owner`). No probability, cryptographic assumption or source execution appears here; the identification of the owner coordinate with a KEM creation index is not claimed. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick
open PqxdhDeploymentInterface (Budget Entry)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget PublicJ designationPrefix)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (parsedOrdinal ordinalFrom returns parses)
open RegistrationNativeLedgerHiding (PublicEntry view)
open RegistrationNativePublicObservation (firstAccept)
open RegistrationNativeCanonicalSelector (reify)
variable {A : Type}

/-- The shared target type: parsed-accept ordinal by creation-capacity index. -/
abbrev Target (budget : Budget) := RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget

/-- Initial-key demand slots: one per Build and Finish call (`B + F`). -/
abbrev Slot (budget : Budget) := PqxdhRecordLiftInterface.Slot (budget.cap 4 + budget.cap 5)

open Classical in
/-- The owner coordinate of a public challenge target: the smallest created owner on the public designation prefix whose published bundle carries the identity field of the challenged accept and the PQ key that accept verifies to. -/
noncomputable def owner (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (target : PublicTarget) :
    Option Nat := do
  let entries := designationPrefix target.before
  let raw ← PqxdhDeploymentTranscript.acceptOf entries target.session
  let accepted ← PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec wire) raw
  let keys ← PqxdhDeploymentTranscript.acceptedKeys crypto accepted
  (List.range (PqxdhDeploymentTranscript.summarize entries).owners.length).find? fun k =>
    decide (PqxdhDeploymentTranscript.Publishes (RegistrationNativeWire.ledgerCodec wire) entries accepted keys.2.pqKey k)

/-- The public target picker: the parsed-accept ordinal of the challenged session and its owner coordinate, inside the budgeted target domain. -/
noncomputable def pick (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (budget : Budget)
    (target : PublicTarget) : Option (Target budget) := do
  let found ← owner crypto wire target
  let ordinal ← parsedOrdinal wire (designationPrefix target.before) target.session
  if first : ordinal < budget.accept then
    if second : found < budget.capacity then some (⟨ordinal, first⟩, ⟨found, second⟩) else none
  else none

/-- The broad initial-payload event at an event client: the guessing event (`w = true`) or the eligibility event (`w = false`). -/
noncomputable def broadEvent {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (w bit : Bool) (result : PublicResult A) : Bool :=
  if w then RegistrationNativePlatformPublicAdapterInitialPayloadEvents.guessingEvent crypto codec guess bit result
  else RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligibilityEvent crypto codec result

/-- The broad event outside the changed-prekey origin exception, restricted to runs whose public challenge target picks `t`. -/
noncomputable def targetEvent (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (budget : Budget) (t : Target budget) (w bit : Bool)
    (result : PublicResult A) : Bool :=
  broadEvent crypto (RegistrationNativeWire.ledgerCodec wire) guess w bit result &&
    !RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.event crypto
      (RegistrationNativeWire.ledgerCodec wire) result.selected &&
    decide (result.selected.bind (pick crypto wire budget) = some t)

/-- A picked target is exactly an owner coordinate and a parsed ordinal of the challenged session. -/
theorem pick_eq_some (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (budget : Budget)
    (target : PublicTarget) (t : Target budget) :
    pick crypto wire budget target = some t ↔
      owner crypto wire target = some t.2.val ∧
        parsedOrdinal wire (designationPrefix target.before) target.session = some t.1.val := by
  constructor
  · intro chosen
    simp only [pick, Option.bind_eq_bind, Option.bind_eq_some_iff] at chosen
    obtain ⟨found, foundEq, ordinal, ordinalEq, rest⟩ := chosen
    split_ifs at rest with first second
    cases rest
    exact ⟨foundEq, ordinalEq⟩
  · rintro ⟨foundEq, ordinalEq⟩
    simp [pick, foundEq, ordinalEq, t.1.isLt, t.2.isLt]

/-- The owner coordinate is the smallest created owner publishing the accepted identity field and PQ key. -/
theorem owner_spec (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (target : PublicTarget) (k : Nat)
    (found : owner crypto wire target = some k) :
    ∃ raw accepted keys,
      PqxdhDeploymentTranscript.acceptOf (designationPrefix target.before) target.session = some raw ∧
      PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec wire) raw = some accepted ∧
      PqxdhDeploymentTranscript.acceptedKeys crypto accepted = some keys ∧
      k < (PqxdhDeploymentTranscript.summarize (designationPrefix target.before)).owners.length ∧
      PqxdhDeploymentTranscript.Publishes (RegistrationNativeWire.ledgerCodec wire) (designationPrefix target.before)
        accepted keys.2.pqKey k ∧
      ∀ j < k, ¬ PqxdhDeploymentTranscript.Publishes (RegistrationNativeWire.ledgerCodec wire)
        (designationPrefix target.before) accepted keys.2.pqKey j := by
  classical
  simp only [owner, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨raw, rawFound, accepted, acceptedFound, keys, keysFound, chosen⟩ := found
  obtain ⟨holds, bound, minimal⟩ := List.find?_range_eq_some.mp chosen
  simp only [decide_eq_true_eq] at holds
  refine ⟨raw, accepted, keys, rawFound, acceptedFound, keysFound, List.mem_range.mp bound, holds,
    fun j earlier publishes => ?_⟩
  have rejected := minimal j earlier
  simp [publishes] at rejected

/-- Broad public eligibility yields an owner coordinate below the number of created owners. -/
theorem owner_some (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (target : PublicTarget)
    (eligible : PublicJ crypto (RegistrationNativeWire.ledgerCodec wire) target) :
    ∃ k, owner crypto wire target = some k ∧
      k < (PqxdhDeploymentTranscript.summarize (designationPrefix target.before)).owners.length := by
  classical
  obtain ⟨_, accepted, keys, k, receipt, verified, created, published⟩ := eligible
  rw [Option.bind_eq_some_iff] at receipt
  obtain ⟨raw, rawFound, acceptedFound⟩ := receipt
  have exists_found : ((List.range (PqxdhDeploymentTranscript.summarize (designationPrefix target.before)).owners.length).find?
      fun j => decide (PqxdhDeploymentTranscript.Publishes (RegistrationNativeWire.ledgerCodec wire)
        (designationPrefix target.before) accepted keys.2.pqKey j)).isSome :=
    List.find?_isSome.mpr ⟨k, List.mem_range.mpr created, decide_eq_true published⟩
  obtain ⟨found, foundEq⟩ := Option.isSome_iff_exists.mp exists_found
  refine ⟨found, ?_, List.mem_range.mp (List.mem_of_find?_eq_some foundEq)⟩
  simp only [owner, Option.bind_eq_bind, rawFound, acceptedFound, verified, Option.bind_some]
  exact foundEq

/-- Under broad public eligibility, and when the public prefix respects the accept and creation budgets, the picker names a target. -/
theorem pick_some (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (budget : Budget)
    (target : PublicTarget) (eligible : PublicJ crypto (RegistrationNativeWire.ledgerCodec wire) target)
    (accepts : PqxdhDeploymentTranscript.acceptCount (designationPrefix target.before) ≤ budget.accept)
    (owners : (PqxdhDeploymentTranscript.summarize (designationPrefix target.before)).owners.length ≤ budget.capacity) :
    ∃ t, pick crypto wire budget target = some t := by
  obtain ⟨found, foundEq, foundBound⟩ := owner_some crypto wire target eligible
  obtain ⟨_, accepted, keys, _, receipt, _⟩ := eligible
  rw [Option.bind_eq_some_iff] at receipt
  obtain ⟨raw, rawFound, _⟩ := receipt
  have present : (parsedOrdinal wire (designationPrefix target.before) target.session).isSome := by
    rw [RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_isSome, rawFound]
    rfl
  obtain ⟨ordinal, ordinalEq⟩ := Option.isSome_iff_exists.mp present
  have ordinalBound := RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_lt_acceptCount wire _ _ _
    ordinalEq
  exact ⟨(⟨ordinal, by omega⟩, ⟨found, by omega⟩), (pick_eq_some crypto wire budget target _).mpr ⟨foundEq, ordinalEq⟩⟩

/-- The accept coordinate of a picked target is the shared parsed-accept ordinal of the challenged session. -/
theorem pick_parsed (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (budget : Budget)
    (target : PublicTarget) (t : Target budget) (chosen : pick crypto wire budget target = some t) :
    parsedOrdinal wire (designationPrefix target.before) target.session = some t.1.val :=
  ((pick_eq_some crypto wire budget target t).mp chosen).2

/-- The owner coordinate of a picked target is the smallest created owner publishing the accepted identity field and PQ key; this is the public side of the owner-index / KEM-creation-index alignment, whose source side is not claimed here. -/
theorem pick_owner (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (budget : Budget)
    (target : PublicTarget) (t : Target budget) (chosen : pick crypto wire budget target = some t) :
    ∃ raw accepted keys,
      PqxdhDeploymentTranscript.acceptOf (designationPrefix target.before) target.session = some raw ∧
      PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec wire) raw = some accepted ∧
      PqxdhDeploymentTranscript.acceptedKeys crypto accepted = some keys ∧
      t.2.val < (PqxdhDeploymentTranscript.summarize (designationPrefix target.before)).owners.length ∧
      PqxdhDeploymentTranscript.Publishes (RegistrationNativeWire.ledgerCodec wire) (designationPrefix target.before)
        accepted keys.2.pqKey t.2.val ∧
      ∀ j < t.2.val, ¬ PqxdhDeploymentTranscript.Publishes (RegistrationNativeWire.ledgerCodec wire)
        (designationPrefix target.before) accepted keys.2.pqKey j :=
  owner_spec crypto wire target t.2.val ((pick_eq_some crypto wire budget target t).mp chosen).1

/-- A picked target whose token is present satisfies broad public eligibility. -/
theorem pick_publicJ (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (budget : Budget)
    (target : PublicTarget) (t : Target budget) (chosen : pick crypto wire budget target = some t)
    (present : target.tokenPresent = true) : PublicJ crypto (RegistrationNativeWire.ledgerCodec wire) target := by
  obtain ⟨raw, accepted, keys, rawFound, acceptedFound, keysFound, bound, publishes, _⟩ :=
    pick_owner crypto wire budget target t chosen
  refine ⟨present, accepted, keys, t.2.val, ?_, keysFound, bound, publishes⟩
  rw [rawFound, Option.bind_some, acceptedFound]

/-- An accept attempt: an accept query, whatever its reply. -/
def acceptEntry (entry : Entry) : Bool :=
  match entry.query with
  | .inl (.inr (.accept _)) => true
  | _ => false

private theorem returns_other (session : Nat) (entry : Entry) (other : acceptEntry entry = false) :
    returns session entry = false := by
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · rfl
  · cases command <;> first | rfl | simp [acceptEntry] at other
  · rfl

private theorem parses_other (wire : RegistrationNativeWire.Wire) (entry : Entry) (other : acceptEntry entry = false) :
    parses wire entry = false := by
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · rfl
  · cases command <;> first | rfl | simp [acceptEntry] at other
  · rfl

private theorem ordinalFrom_filter (wire : RegistrationNativeWire.Wire) (session : Nat) :
    ∀ (parsed : Nat) (entries : List Entry),
      ordinalFrom wire session parsed (entries.filter acceptEntry) = ordinalFrom wire session parsed entries
  | _, [] => rfl
  | parsed, entry :: rest => by
      cases accept : acceptEntry entry
      · rw [List.filter_cons_of_neg (by simp [accept]), ordinalFrom_filter wire session parsed rest]
        simp [ordinalFrom, returns_other session entry accept, parses_other wire entry accept]
      · rw [List.filter_cons_of_pos accept]
        simp only [ordinalFrom, ordinalFrom_filter wire session _ rest]

/-- The parsed ordinal depends only on the accept attempts of a transcript. -/
theorem parsedOrdinal_accepts (wire : RegistrationNativeWire.Wire) (session : Nat) (first second : List Entry)
    (same : first.filter acceptEntry = second.filter acceptEntry) :
    parsedOrdinal wire first session = parsedOrdinal wire second session := by
  unfold RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal
  rw [← ordinalFrom_filter wire session 0 first, same, ordinalFrom_filter]

/-- The accept coordinate of a picked target is the ordinal that the tracked public scanner `firstAccept` returns for the challenged session, on every reified public transcript with the same accept attempts as the designation prefix. -/
theorem pick_firstAccept (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (budget : Budget)
    (target : PublicTarget) (t : Target budget) (chosen : pick crypto wire budget target = some t)
    (transcript : List PublicEntry)
    (same : (designationPrefix target.before).filter acceptEntry =
      (transcript.map fun entry => (reify entry).erase).filter acceptEntry) :
    (firstAccept wire target.session transcript).map Prod.fst = some t.1.val := by
  rw [← RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_firstAccept,
    ← parsedOrdinal_accepts wire target.session _ _ same]
  exact pick_parsed crypto wire budget target t chosen

/-- The same agreement on the native public view of an erased native ledger transcript. -/
theorem pick_native (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (budget : Budget)
    (target : PublicTarget) (t : Target budget) (chosen : pick crypto wire budget target = some t)
    (transcript : List RegistrationNativeInterface.Entry)
    (same : (designationPrefix target.before).filter acceptEntry =
      (transcript.map RegistrationNativeInterface.Entry.erase).filter acceptEntry) :
    (firstAccept wire target.session (transcript.map view)).map Prod.fst = some t.1.val := by
  rw [← RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_native,
    ← parsedOrdinal_accepts wire target.session _ _ same]
  exact pick_parsed crypto wire budget target t chosen

/-- Accept-ordinal versus session-handle: when the parsed ordinal of the challenged session differs from its handle, the picked accept coordinate is not the handle. -/
theorem pick_not_handle (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (budget : Budget)
    (target : PublicTarget) (t : Target budget) (chosen : pick crypto wire budget target = some t)
    (differs : parsedOrdinal wire (designationPrefix target.before) target.session ≠ some target.session) :
    t.1.val ≠ target.session := by
  intro same
  rw [pick_parsed crypto wire budget target t chosen, same] at differs
  exact differs rfl

/-- The broad event implies the existing eligibility event, at either event client. -/
theorem broadEvent_eligibility {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (w bit : Bool) (result : PublicResult A)
    (broad : broadEvent crypto codec guess w bit result = true) :
    RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligibilityEvent crypto codec result = true := by
  cases w
  · simpa [broadEvent] using broad
  · simp only [broadEvent, ↓reduceIte, RegistrationNativePlatformPublicAdapterInitialPayloadEvents.guessingEvent,
      Bool.and_eq_true] at broad
    exact broad.1

/-- The broad event names a selected public target satisfying broad public eligibility. -/
theorem broadEvent_selected {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (w bit : Bool) (result : PublicResult A)
    (broad : broadEvent crypto codec guess w bit result = true) :
    ∃ target, result.selected = some target ∧ PublicJ crypto codec target := by
  have eligible := broadEvent_eligibility crypto codec guess w bit result broad
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligibilityEvent
    RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligible at eligible
  cases selected : result.selected with
  | none => simp [selected] at eligible
  | some target => exact ⟨target, rfl, by simpa [selected] using eligible⟩

/-- The per-target event is the broad event outside the origin exception at the picked target. -/
theorem targetEvent_eq_true (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (budget : Budget) (t : Target budget) (w bit : Bool)
    (result : PublicResult A) :
    targetEvent crypto wire guess budget t w bit result = true ↔
      broadEvent crypto (RegistrationNativeWire.ledgerCodec wire) guess w bit result = true ∧
        RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.event crypto
          (RegistrationNativeWire.ledgerCodec wire) result.selected = false ∧
        result.selected.bind (pick crypto wire budget) = some t := by
  simp only [targetEvent, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_assoc]

/-- Every per-target event lies below the broad event. -/
theorem targetEvent_le (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (budget : Budget) (t : Target budget) (w bit : Bool)
    (result : PublicResult A) (event : targetEvent crypto wire guess budget t w bit result = true) :
    broadEvent crypto (RegistrationNativeWire.ledgerCodec wire) guess w bit result = true :=
  ((targetEvent_eq_true crypto wire guess budget t w bit result).mp event).1

/-- Every per-target event excludes the changed-prekey origin exception. -/
theorem targetEvent_origin (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (budget : Budget) (t : Target budget) (w bit : Bool)
    (result : PublicResult A) (event : targetEvent crypto wire guess budget t w bit result = true) :
    RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.event crypto
      (RegistrationNativeWire.ledgerCodec wire) result.selected = false :=
  ((targetEvent_eq_true crypto wire guess budget t w bit result).mp event).2.1

/-- Per-target events of different targets are disjoint. -/
theorem targetEvent_disjoint (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (budget : Budget) (t t' : Target budget) (w bit : Bool)
    (result : PublicResult A) (event : targetEvent crypto wire guess budget t w bit result = true)
    (other : targetEvent crypto wire guess budget t' w bit result = true) : t = t' := by
  have picked := ((targetEvent_eq_true crypto wire guess budget t w bit result).mp event).2.2
  have picked' := ((targetEvent_eq_true crypto wire guess budget t' w bit result).mp other).2.2
  rw [picked] at picked'
  exact Option.some.inj picked'

/-- The per-target events cover the broad event outside the origin exception whenever the selected public prefix respects the accept and creation budgets. -/
theorem targetEvent_cover (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (budget : Budget) (w bit : Bool)
    (result : PublicResult A)
    (broad : broadEvent crypto (RegistrationNativeWire.ledgerCodec wire) guess w bit result = true)
    (ordinary : RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.event crypto
      (RegistrationNativeWire.ledgerCodec wire) result.selected = false)
    (ranges : ∀ target, result.selected = some target →
      PqxdhDeploymentTranscript.acceptCount (designationPrefix target.before) ≤ budget.accept ∧
        (PqxdhDeploymentTranscript.summarize (designationPrefix target.before)).owners.length ≤ budget.capacity) :
    ∃ t, targetEvent crypto wire guess budget t w bit result = true := by
  obtain ⟨target, selected, eligible⟩ :=
    broadEvent_selected crypto (RegistrationNativeWire.ledgerCodec wire) guess w bit result broad
  obtain ⟨accepts, owners⟩ := ranges target selected
  obtain ⟨t, chosen⟩ := pick_some crypto wire budget target eligible accepts owners
  refine ⟨t, (targetEvent_eq_true crypto wire guess budget t w bit result).mpr ⟨broad, ordinary, ?_⟩⟩
  rw [selected, Option.bind_some, chosen]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.Target' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.Target
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.Slot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.Slot
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.owner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.broadEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.broadEvent
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_eq_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_eq_some
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.owner_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.owner_spec
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.owner_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.owner_some
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_some
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_parsed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_owner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_publicJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_publicJ
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.acceptEntry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.acceptEntry
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.parsedOrdinal_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.parsedOrdinal_accepts
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_firstAccept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_firstAccept
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_not_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_not_handle
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.broadEvent_eligibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.broadEvent_eligibility
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.broadEvent_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.broadEvent_selected
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent_eq_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent_eq_true
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent_le
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent_origin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent_disjoint
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent_cover
