-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeLorCanonical

/-! Shared target coordinates for the public-adapter security endpoints. A target is a pair `(a, c)` in `Fin budget.accept × Fin budget.capacity`, where `capacity = create + 1`. The first coordinate is a parsed-accept ordinal: the number of earlier accept calls whose init bytes parse, regardless of whether those accepts were then rejected. It is not the session handle that a successful accept returns (the Server numbers handles by its retained sessions, so a parsed accept that is refused later shifts the parsed ordinal but not the handle) and not the raw position among all accept calls (unparsable accepts are not counted). `parsedOrdinal` computes the parsed ordinal of a session handle from the public transcript only: it reads accept queries, their init bytes and their handle replies, and nothing else, so it is a function of the mode-P view (`parsedOrdinal_view`). It agrees with the tracked public scanner `RegistrationNativePublicObservation.firstAccept` on reified public transcripts (`parsedOrdinal_firstAccept`) and on native ledger transcripts (`parsedOrdinal_native`). The tracked canonical picker `RegistrationNativeLorCanonical.chooseFrom` returns, as its first coordinate, exactly the parsed ordinal of the session that the original public designation names, and as its second coordinate the designated owner index (`chooseFrom_parsed`, `choose_parsed`). A closed control shows that the three accept identifiers differ on a prefix with one unparsable and one parsed but refused accept before the target. The identification of the designated owner index with a KEM creation index is not claimed here. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates
open PqxdhDeploymentInterface (Budget Entry Handle)
open RegistrationNativeLedgerHiding (PublicEntry view)
open RegistrationNativePublicObservation (firstFrom firstAccept acceptPublic parsedPublic)
open RegistrationNativeCanonicalSelector (reify)

/-- The single shared target type: parsed-accept ordinal by creation-capacity index. -/
abbrev Target (budget : Budget) := Fin budget.accept × Fin budget.capacity

/-- The shared target type is the canonical selector's target type and the canonical picker's range. -/
theorem target_selector (budget : Budget) : Target budget = RegistrationNativeCanonicalSelector.Target budget := rfl

/-- There are exactly `budget.targets = accept * (create + 1)` targets. -/
theorem target_card (budget : Budget) : Fintype.card (Target budget) = budget.targets := by
  simp only [Target, Fintype.card_prod, Fintype.card_fin, Budget.targets]

/-- An accept entry whose reply is the session handle `session`. -/
def returns (session : Nat) : Entry → Bool
  | ⟨.inl (.inr (.accept _)), some handle⟩ => decide (handle = session)
  | _ => false

/-- An accept entry whose init bytes parse; the reply is not read. -/
def parses (wire : RegistrationNativeWire.Wire) (entry : Entry) : Bool :=
  match entry.query with
  | .inl (.inr (.accept raw)) => (RegistrationNativeWire.readInit wire raw).isSome
  | _ => false

/-- Scan for the accept that returned `session`, counting earlier accepts whose init bytes parse from `parsed`. -/
def ordinalFrom (wire : RegistrationNativeWire.Wire) (session parsed : Nat) : List Entry → Option Nat
  | [] => none
  | first :: rest =>
      if returns session first then some parsed
      else ordinalFrom wire session (parsed + if parses wire first then 1 else 0) rest

/-- Parsed-accept ordinal of the accept that returned `session`: the number of earlier accept entries whose init bytes parse (the counter convention of `RegistrationNativePublicObservation.firstFrom` and of the frontend's `parsedAccepts`). -/
def parsedOrdinal (wire : RegistrationNativeWire.Wire) (entries : List Entry) (session : Nat) : Option Nat :=
  ordinalFrom wire session 0 entries

private theorem returns_reify (session : Nat) (entry : PublicEntry) :
    returns session (reify entry).erase = (acceptPublic session entry).isSome := by
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · rfl
  · cases command <;> try rfl
    rename_i raw
    cases reply with
    | none => rfl
    | some handle =>
        by_cases same : handle = session
        · simp [returns, acceptPublic, reify, RegistrationNativeInterface.Entry.erase,
            RegistrationNativeInterface.eraseCommand, same]
        · simp [returns, acceptPublic, reify, RegistrationNativeInterface.Entry.erase,
            RegistrationNativeInterface.eraseCommand, same]
  · rfl

private theorem parses_reify (wire : RegistrationNativeWire.Wire) (entry : PublicEntry) :
    parses wire (reify entry).erase = parsedPublic wire entry := by
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · rfl
  · cases command <;> rfl
  · rfl

private theorem ordinalFrom_firstFrom (wire : RegistrationNativeWire.Wire) (session : Nat) :
    ∀ (parsed : Nat) (transcript : List PublicEntry),
      ordinalFrom wire session parsed (transcript.map fun entry => (reify entry).erase) =
        (firstFrom wire session parsed transcript).map Prod.fst
  | _, [] => rfl
  | parsed, first :: rest => by
      simp only [List.map_cons, ordinalFrom, firstFrom, returns_reify, parses_reify]
      cases accepted : acceptPublic session first with
      | none => simpa using ordinalFrom_firstFrom wire session _ rest
      | some raw => rfl

/-- On a reified public transcript the parsed ordinal is the ordinal returned by the tracked public scanner. -/
theorem parsedOrdinal_firstAccept (wire : RegistrationNativeWire.Wire) (transcript : List PublicEntry)
    (session : Nat) :
    parsedOrdinal wire (transcript.map fun entry => (reify entry).erase) session =
      (firstAccept wire session transcript).map Prod.fst :=
  ordinalFrom_firstFrom wire session 0 transcript

private theorem returns_view (session : Nat) (first second : Entry) (same : first.view .P = second.view .P) :
    returns session first = returns session second :=
  PqxdhDeploymentTranscript.view_respects (returns session) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) first second same

private theorem parses_view (wire : RegistrationNativeWire.Wire) (first second : Entry)
    (same : first.view .P = second.view .P) : parses wire first = parses wire second :=
  PqxdhDeploymentTranscript.view_respects (parses wire) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) first second same

private theorem ordinalFrom_view (wire : RegistrationNativeWire.Wire) (session : Nat) :
    ∀ (parsed : Nat) (first second : List Entry), PqxdhDeploymentTranscript.SameView first second →
      ordinalFrom wire session parsed first = ordinalFrom wire session parsed second
  | _, [], [], _ => rfl
  | _, [], _ :: _, same => by simp [PqxdhDeploymentTranscript.SameView] at same
  | _, _ :: _, [], same => by simp [PqxdhDeploymentTranscript.SameView] at same
  | parsed, entry :: rest, other :: rest', same => by
      simp only [PqxdhDeploymentTranscript.SameView, List.map_cons, List.cons.injEq] at same
      simp only [ordinalFrom, returns_view session entry other same.1, parses_view wire entry other same.1,
        ordinalFrom_view wire session _ rest rest' same.2]

/-- The parsed ordinal is public: it depends only on the mode-P view of the transcript. -/
theorem parsedOrdinal_view (wire : RegistrationNativeWire.Wire) (session : Nat) (first second : List Entry)
    (same : PqxdhDeploymentTranscript.SameView first second) :
    parsedOrdinal wire first session = parsedOrdinal wire second session :=
  ordinalFrom_view wire session 0 first second same

/-- On the erased native ledger transcript the parsed ordinal is the tracked scanner's ordinal on the native public view. -/
theorem parsedOrdinal_native (wire : RegistrationNativeWire.Wire)
    (transcript : List RegistrationNativeInterface.Entry) (session : Nat) :
    parsedOrdinal wire (transcript.map RegistrationNativeInterface.Entry.erase) session =
      (firstAccept wire session (transcript.map view)).map Prod.fst := by
  rw [← parsedOrdinal_view wire session _ _ (RegistrationNativeCanonicalSelector.erased_transcript transcript)]
  exact parsedOrdinal_firstAccept wire (transcript.map view) session

private theorem returns_acceptOf (session : Nat) (entry : Entry) :
    returns session entry = (PqxdhDeploymentTranscript.acceptOf [entry] session).isSome := by
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · rfl
  · cases command <;> try rfl
    cases reply with
    | none => rfl
    | some handle =>
        by_cases same : handle = session
        · simp [returns, PqxdhDeploymentTranscript.acceptOf, same]
        · simp [returns, PqxdhDeploymentTranscript.acceptOf, same]
  · rfl

private theorem acceptOf_cons (session : Nat) (first : Entry) (rest : List Entry) :
    PqxdhDeploymentTranscript.acceptOf (first :: rest) session =
      (PqxdhDeploymentTranscript.acceptOf [first] session).or (PqxdhDeploymentTranscript.acceptOf rest session) := by
  simp only [PqxdhDeploymentTranscript.acceptOf, List.findSome?_cons, List.findSome?_nil]
  split <;> simp_all

private theorem ordinalFrom_isSome (wire : RegistrationNativeWire.Wire) (session : Nat) :
    ∀ (parsed : Nat) (entries : List Entry),
      (ordinalFrom wire session parsed entries).isSome = (PqxdhDeploymentTranscript.acceptOf entries session).isSome
  | _, [] => rfl
  | parsed, first :: rest => by
      rw [acceptOf_cons]
      simp only [ordinalFrom]
      cases hit : PqxdhDeploymentTranscript.acceptOf [first] session with
      | none =>
          rw [returns_acceptOf, hit]
          simpa using ordinalFrom_isSome wire session _ rest
      | some raw =>
          rw [returns_acceptOf, hit]
          rfl

/-- A parsed ordinal exists exactly when some accept returned the session handle. -/
theorem parsedOrdinal_isSome (wire : RegistrationNativeWire.Wire) (entries : List Entry) (session : Nat) :
    (parsedOrdinal wire entries session).isSome = (PqxdhDeploymentTranscript.acceptOf entries session).isSome :=
  ordinalFrom_isSome wire session 0 entries

private theorem acceptCount_cons (first : Entry) (rest : List Entry) :
    PqxdhDeploymentTranscript.acceptCount (first :: rest) =
      PqxdhDeploymentTranscript.acceptCount rest + PqxdhDeploymentTranscript.acceptCount [first] := by
  simp only [PqxdhDeploymentTranscript.acceptCount, List.countP_cons, List.countP_nil, Nat.zero_add]

private theorem returns_accept (session : Nat) (entry : Entry) (hit : returns session entry = true) :
    PqxdhDeploymentTranscript.acceptCount [entry] = 1 := by
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · simp [returns] at hit
  · cases command <;> first | rfl | simp [returns] at hit
  · simp [returns] at hit

private theorem parses_accept (wire : RegistrationNativeWire.Wire) (entry : Entry) :
    (if parses wire entry then 1 else 0) ≤ PqxdhDeploymentTranscript.acceptCount [entry] := by
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · simp [parses]
  · cases command <;> first | (simp [parses]; done) | (simp [PqxdhDeploymentTranscript.acceptCount]; split <;> omega)
  · simp [parses]

private theorem ordinalFrom_lt (wire : RegistrationNativeWire.Wire) (session : Nat) :
    ∀ (parsed : Nat) (entries : List Entry) (n : Nat), ordinalFrom wire session parsed entries = some n →
      n < parsed + PqxdhDeploymentTranscript.acceptCount entries
  | _, [], _, found => by simp [ordinalFrom] at found
  | parsed, first :: rest, n, found => by
      rw [acceptCount_cons]
      simp only [ordinalFrom] at found
      by_cases hit : returns session first = true
      · simp only [hit, ite_true, Option.some.injEq] at found
        have one := returns_accept session first hit
        omega
      · simp only [hit, Bool.false_eq_true, ite_false] at found
        have later := ordinalFrom_lt wire session _ rest n found
        have counted := parses_accept wire first
        omega

/-- The parsed ordinal is strictly below the number of accept attempts in the transcript. -/
theorem parsedOrdinal_lt_acceptCount (wire : RegistrationNativeWire.Wire) (entries : List Entry) (session n : Nat)
    (found : parsedOrdinal wire entries session = some n) : n < PqxdhDeploymentTranscript.acceptCount entries := by
  simpa using ordinalFrom_lt wire session 0 entries n found

/-- A budgeted designation is an in-range unbudgeted designation. -/
theorem designateIn_some {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64) (budget : Budget)
    (transcript : List Entry) (handle : Handle) (target : Target budget)
    (designated : PqxdhDeploymentTranscript.designateIn crypto codec serverKid budget transcript handle = some target) :
    PqxdhDeploymentTranscript.designate crypto codec serverKid transcript handle = some (target.1.val, target.2.val) := by
  simp only [PqxdhDeploymentTranscript.designateIn, Option.bind_eq_some_iff] at designated
  obtain ⟨⟨session, owner⟩, found, inRange⟩ := designated
  split_ifs at inRange with first second
  cases inRange
  exact found

/-- The owner coordinate of a Server-peer designation is the smallest created owner index whose published bundle carries the accepted identity field and the PQ key that the designated session's accept bytes verify to. This is the public-transcript side of the owner-index / KEM-creation-index alignment; the source side is not claimed here. -/
theorem designate_peer_smallest {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid keyId : U64)
    (transcript : List Entry) (session k : Nat)
    (designated : PqxdhDeploymentTranscript.designate crypto codec serverKid transcript (.peer keyId) = some (session, k)) :
    ∃ raw accepted keys, PqxdhDeploymentTranscript.acceptOf transcript session = some raw ∧
      PqxdhDeploymentTranscript.candidateOf codec raw = some accepted ∧
      PqxdhDeploymentTranscript.acceptedKeys crypto accepted = some keys ∧
      k < (PqxdhDeploymentTranscript.summarize transcript).owners.length ∧
      PqxdhDeploymentTranscript.Publishes codec transcript accepted keys.2.pqKey k ∧
      ∀ j < k, ¬ PqxdhDeploymentTranscript.Publishes codec transcript accepted keys.2.pqKey j := by
  classical
  simp only [PqxdhDeploymentTranscript.designate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at designated
  obtain ⟨⟨linked, response⟩, _linkFound, raw, rawFound, accepted, acceptedFound, keys, keysFound, chosen,
    chosenFound, same⟩ := designated
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨holds, bound, minimal⟩ := List.find?_range_eq_some.mp chosenFound
  simp only [decide_eq_true_eq] at holds
  refine ⟨raw, accepted, keys, rawFound, acceptedFound, keysFound, List.mem_range.mp bound, holds, fun j earlier publishes => ?_⟩
  have rejected := minimal j earlier
  simp [publishes] at rejected

/-- The canonical picker's accept coordinate is the parsed ordinal of the session that the original public designation of the first recorded test (`PqxdhRecordLiftIdeal.firstTest`) names, and its creation coordinate is that designation's owner index. -/
theorem chooseFrom_parsed (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (budget : Budget) (transcript : List PublicEntry) (target : Target budget)
    (chosen : RegistrationNativeLorCanonical.chooseFrom crypto wire serverKeyId budget transcript = some target) :
    ∃ handle session, PqxdhRecordLiftIdeal.firstTest (transcript.map fun entry => (reify entry).erase) = some handle ∧
      PqxdhDeploymentTranscript.designateIn crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId budget
        (transcript.map fun entry => (reify entry).erase) handle = some (session, target.2) ∧
      parsedOrdinal wire (transcript.map fun entry => (reify entry).erase) session.val = some target.1.val := by
  simp only [RegistrationNativeLorCanonical.chooseFrom, Option.bind_eq_bind, Option.bind_eq_some_iff] at chosen
  obtain ⟨handle, tested, ⟨session, owner⟩, designated, ⟨first, raw⟩, scanned, inRange⟩ := chosen
  split_ifs at inRange with bound
  cases inRange
  refine ⟨handle, session, tested, designated, ?_⟩
  rw [parsedOrdinal_firstAccept, scanned]
  rfl

/-- On a consistent native ledger the canonical picker's coordinates are read off the original ledger transcript: the parsed ordinal of the designated session and the designated owner index. -/
theorem choose_parsed (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (budget : Budget) (ledger : RegistrationNativeLedger.State) (consistent : RegistrationNativeLedger.Consistent ledger)
    (target : Target budget)
    (chosen : RegistrationNativeLorCanonical.choose crypto wire serverKeyId budget ledger = some target) :
    ∃ handle session, PqxdhRecordLiftIdeal.firstTest ledger.ledger.transcript = some handle ∧
      PqxdhDeploymentTranscript.designateIn crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId budget
        ledger.ledger.transcript handle = some (session, target.2) ∧
      parsedOrdinal wire ledger.ledger.transcript session.val = some target.1.val := by
  rw [RegistrationNativeLorCanonical.choose_literal crypto wire serverKeyId budget ledger consistent] at chosen
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at chosen
  obtain ⟨handle, tested, ⟨session, owner⟩, designated, ⟨first, raw⟩, scanned, inRange⟩ := chosen
  split_ifs at inRange with bound
  cases inRange
  refine ⟨handle, session, tested, designated, ?_⟩
  rw [consistent, parsedOrdinal_native, scanned]
  rfl

/-- A closed wire for the control: the empty byte string does not parse, every nonempty one does. -/
private def controlWire : RegistrationNativeWire.Wire where
  decodeInit := fun bytes => match bytes with
    | [] => none
    | _ :: _ => some ⟨default, default, default, default⟩
  encodeInit := fun _ => .None
  decodeResponse := fun _ => none
  encodeResponse := fun _ => .None
  parseFrame := fun _ => none
  frameWrite := fun _ => none

/-- An unparsable refused accept, a parsed but refused accept, then the accept that returned session handle 0. -/
private def controlTranscript : List Entry :=
  [⟨.inl (.inr (.accept [])), none⟩, ⟨.inl (.inr (.accept [0])), none⟩, ⟨.inl (.inr (.accept [1])), some 0⟩]

/-- Control: the parsed ordinal (1) differs from the session handle (0) and from the raw accept position (2). -/
example : parsedOrdinal controlWire controlTranscript 0 = some 1 ∧
    parsedOrdinal controlWire controlTranscript 0 ≠ some 0 ∧
    parsedOrdinal controlWire controlTranscript 0 ≠ some 2 := by
  decide

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.Target' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.Target
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.target_selector' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.target_selector
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.target_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.target_card
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.returns' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.returns
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parses
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_firstAccept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_firstAccept
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_isSome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_isSome
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_lt_acceptCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_lt_acceptCount
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.designateIn_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.designateIn_some
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.chooseFrom_parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.chooseFrom_parsed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.choose_parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.choose_parsed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.designate_peer_smallest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.designate_peer_smallest
