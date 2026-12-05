-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness
/-! The stop rule of the live forward-secrecy stop normalisation, for one session coordinate `σ = (a, c)` (parsed accept ordinal `a`, honest KEM creation `c`).

`stopRequest σ transcript handles` names the live reads that would disclose the protected secrets of `σ`, decided from the current public ledger transcript and the current KEM roster `handles` (owner index to KEM creation, `roster`), never from a secret: a read of the ML-KEM field of an owner whose KEM handle is `c`, and a read of the root or root input of the registration token whose handle was returned by the parsed accept number `a` with decodable accept bytes (`parsedSession`). Two distinct handles returned by the same parsed accept number with decodable accept bytes cannot exist (`parsedSession_unique`: the earlier of the two accepts is itself counted as parsed), and a parsed session keeps its ordinal when the transcript grows (`parsedSession_prefix`); both are pure list facts about the transcript. The witness linkage of a tested session always satisfies `parsedSession` at its accept ordinal (`link_parsed`), because `link` decodes the accept bytes to obtain the encapsulation key. Under owner/KEM alignment of the roster (`Ranked`: the owner at index `i` holds creation `i`) every stopped address is a stable stopped address (`stableStop`: owner `c` itself, or a token field of the parsed accept `a`), which stays stopped when the transcript grows. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule
open PqxdhDeploymentInterface (Budget Entry)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (parsedOrdinal ordinalFrom returns parses)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session)

/-! ### Parsed accepts of the public transcript -/

/-- The handle `session` was returned by the parsed accept number `ordinal`, and its first returning accept bytes decode. -/
def parsedSession (wire : RegistrationNativeWire.Wire) (transcript : List Entry) (session ordinal : Nat) : Bool :=
  decide (parsedOrdinal wire transcript session = some ordinal) &&
    ((PqxdhDeploymentTranscript.acceptOf transcript session).bind (RegistrationNativeWire.readInit wire)).isSome

private theorem returns_iff (session : Nat) (entry : Entry) :
    returns session entry = true ↔ ∃ raw, entry = ⟨.inl (.inr (.accept raw)), some session⟩ := by
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · simp [returns]
  · cases command <;> try simp [returns]
    cases reply with
    | none => simp
    | some handle => constructor <;> intro h <;> simp_all
  · simp [returns]

private theorem acceptOf_skip (session : Nat) (entry : Entry) (rest : List Entry) (miss : returns session entry = false) :
    PqxdhDeploymentTranscript.acceptOf (entry :: rest) session = PqxdhDeploymentTranscript.acceptOf rest session := by
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · rfl
  · cases command <;> try rfl
    cases reply with
    | none => rfl
    | some handle =>
        simp only [returns, decide_eq_false_iff_not] at miss
        simp [PqxdhDeploymentTranscript.acceptOf, miss]
  · rfl

private theorem ordinalFrom_ge (wire : RegistrationNativeWire.Wire) (session : Nat) :
    ∀ (entries : List Entry) (parsed ordinal : Nat), ordinalFrom wire session parsed entries = some ordinal → parsed ≤ ordinal
  | [], _, _, found => by simp [ordinalFrom] at found
  | first :: rest, parsed, ordinal, found => by
      simp only [ordinalFrom] at found
      split at found
      · simp at found; omega
      · have := ordinalFrom_ge wire session rest _ ordinal found
        omega

private theorem unique_from (wire : RegistrationNativeWire.Wire) (left right ordinal : Nat) :
    ∀ (entries : List Entry) (parsed : Nat),
      ordinalFrom wire left parsed entries = some ordinal → ordinalFrom wire right parsed entries = some ordinal →
      ((PqxdhDeploymentTranscript.acceptOf entries left).bind (RegistrationNativeWire.readInit wire)).isSome = true →
      ((PqxdhDeploymentTranscript.acceptOf entries right).bind (RegistrationNativeWire.readInit wire)).isSome = true →
      left = right
  | [], _, found, _, _, _ => by simp [ordinalFrom] at found
  | first :: rest, parsed, leftFound, rightFound, leftParsed, rightParsed => by
      by_cases leftHit : returns left first = true
      · obtain ⟨raw, rfl⟩ := (returns_iff left _).1 leftHit
        by_cases same : left = right
        · exact same
        · exfalso
          have rightMiss : returns right (⟨.inl (.inr (.accept raw)), some left⟩ : Entry) = false := by
            simp [returns, same]
          have parsesFirst : (RegistrationNativeWire.readInit wire raw).isSome = true := by
            simpa [PqxdhDeploymentTranscript.acceptOf, List.findSome?_cons] using leftParsed
          simp only [ordinalFrom, leftHit, ite_true, Option.some.injEq] at leftFound
          simp only [ordinalFrom, rightMiss, Bool.false_eq_true, ite_false] at rightFound
          have bound := ordinalFrom_ge wire right rest _ ordinal rightFound
          simp only [parses, parsesFirst, ite_true] at bound
          omega
      · have leftMiss : returns left first = false := by simpa using leftHit
        by_cases rightHit : returns right first = true
        · obtain ⟨raw, rfl⟩ := (returns_iff right _).1 rightHit
          by_cases same : left = right
          · exact same
          · exfalso
            have parsesFirst : (RegistrationNativeWire.readInit wire raw).isSome = true := by
              simpa [PqxdhDeploymentTranscript.acceptOf, List.findSome?_cons] using rightParsed
            simp only [ordinalFrom, rightHit, ite_true, Option.some.injEq] at rightFound
            simp only [ordinalFrom, leftMiss, Bool.false_eq_true, ite_false] at leftFound
            have bound := ordinalFrom_ge wire left rest _ ordinal leftFound
            simp only [parses, parsesFirst, ite_true] at bound
            omega
        · have rightMiss : returns right first = false := by simpa using rightHit
          simp only [ordinalFrom, leftMiss, rightMiss, Bool.false_eq_true, ite_false] at leftFound rightFound
          rw [acceptOf_skip left first rest leftMiss] at leftParsed
          rw [acceptOf_skip right first rest rightMiss] at rightParsed
          exact unique_from wire left right ordinal rest _ leftFound rightFound leftParsed rightParsed

/-- Two handles returned by the same parsed accept number, both with decodable accept bytes, are equal. -/
theorem parsedSession_unique (wire : RegistrationNativeWire.Wire) (transcript : List Entry) (left right ordinal : Nat)
    (first : parsedSession wire transcript left ordinal = true) (second : parsedSession wire transcript right ordinal = true) :
    left = right := by
  simp only [parsedSession, Bool.and_eq_true, decide_eq_true_eq] at first second
  exact unique_from wire left right ordinal transcript 0 first.1 second.1 first.2 second.2

private theorem ordinalFrom_append (wire : RegistrationNativeWire.Wire) (session ordinal : Nat) (later : List Entry) :
    ∀ (entries : List Entry) (parsed : Nat), ordinalFrom wire session parsed entries = some ordinal →
      ordinalFrom wire session parsed (entries ++ later) = some ordinal
  | [], _, found => by simp [ordinalFrom] at found
  | first :: rest, parsed, found => by
      simp only [List.cons_append, ordinalFrom] at found ⊢
      split at found
      · rename_i hit
        simp only [hit, ite_true]
        exact found
      · rename_i miss
        simp only [miss, Bool.false_eq_true, ite_false]
        exact ordinalFrom_append wire session ordinal later rest _ found

/-- A parsed session stays parsed with the same ordinal when the transcript is extended. -/
theorem parsedSession_prefix (wire : RegistrationNativeWire.Wire) (transcript extended : List Entry) (session ordinal : Nat)
    (grows : transcript <+: extended) (found : parsedSession wire transcript session ordinal = true) :
    parsedSession wire extended session ordinal = true := by
  obtain ⟨later, rfl⟩ := grows
  simp only [parsedSession, Bool.and_eq_true, decide_eq_true_eq] at found ⊢
  obtain ⟨ordinalFound, accepted⟩ := found
  refine ⟨ordinalFrom_append wire session ordinal later transcript 0 ordinalFound, ?_⟩
  obtain ⟨raw, rawFound⟩ := Option.isSome_iff_exists.mp (Option.isSome_of_isSome_bind accepted)
  have extendedFound : PqxdhDeploymentTranscript.acceptOf (transcript ++ later) session = some raw := by
    simp only [PqxdhDeploymentTranscript.acceptOf, List.findSome?_append] at rawFound ⊢
    rw [rawFound]
    rfl
  rw [extendedFound]
  rw [rawFound] at accepted
  exact accepted

/-- The witness linkage of a session satisfies `parsedSession` at its accept ordinal: `link` parses the ordinal and decodes the accept bytes for the encapsulation key. -/
theorem link_parsed (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (transcript : List Entry)
    (keys : List PqxdhKemIndCca.MlKem768PublicKey) (handles : List Nat) (handle : PqxdhDeploymentInterface.Handle)
    (session : Nat) (linked : RegistrationNativePlatformPublicAdapterLiveFsWitness.Link)
    (found : RegistrationNativePlatformPublicAdapterLiveFsWitness.link crypto wire transcript keys handles handle session =
      some linked) :
    parsedSession wire transcript linked.session linked.accept = true := by
  have same := (RegistrationNativePlatformPublicAdapterLiveFsWitness.link_owner crypto wire transcript keys handles handle session
    linked found).1
  simp only [RegistrationNativePlatformPublicAdapterLiveFsWitness.link, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨accept, ordinalFound, key, keyFound, rest⟩ := found
  have acceptEq : linked.accept = accept := by
    obtain ⟨creation, _, built⟩ := rest
    cases handle with
    | peer _ =>
        simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at built
        obtain ⟨owner, _, built⟩ := built
        rw [← built]
    | owner index =>
        dsimp only at built
        split_ifs at built
        · simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at built
          rw [← built]
        · simp at built
  rw [same, acceptEq]
  simp only [parsedSession, ordinalFound, decide_true, Bool.true_and]
  simp only [RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at keyFound
  obtain ⟨raw, rawFound, accepted, candidateFound, _⟩ := keyFound
  simp only [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at candidateFound
  obtain ⟨reader, readFound, _⟩ := candidateFound
  simp only [rawFound, Option.bind_some]
  change (RegistrationNativeWire.readInit wire raw).isSome = true
  simp only [RegistrationNativeWire.ledgerCodec] at readFound
  rw [readFound]
  rfl

/-! ### The stop rule -/

section rule
variable {budget : Budget}

/-- The KEM handles of a native Beacon roster, by owner index. -/
def roster {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}
    (native : RegistrationNativeExperiment.State n KemSK source) : List Nat :=
  native.beacons.map RegistrationNativeBeaconFrontend.Owner.kemHandle

/-- The reads stopped for session coordinate `σ`, given the current public ledger transcript and the current KEM roster: the ML-KEM field of an owner holding creation `σ.2`, and the token root or root input of the handle of parsed accept `σ.1`. -/
noncomputable def stopRequest (σ : Session budget) (transcript : List Entry) (handles : List Nat) : Request → Bool
  | .beacon index .kem => decide (handles[index]? = some σ.2.val)
  | .tokenRoot session => parsedSession (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      transcript session σ.1.val
  | .tokenInput session => parsedSession (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      transcript session σ.1.val
  | _ => false

/-- Owner/KEM alignment of a roster: the owner at index `i` holds KEM creation `i`. -/
def Ranked (handles : List Nat) : Prop :=
  ∀ index handle : Nat, handles[index]? = some handle → handle = index

/-- The stopped addresses of `σ` in roster-independent form (valid under alignment): the ML-KEM field of owner `σ.2` and the token fields of the handle of parsed accept `σ.1`. -/
noncomputable def stableStop (σ : Session budget) (transcript : List Entry) : Request → Bool
  | .beacon index .kem => decide (index = σ.2.val)
  | .tokenRoot session => parsedSession (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      transcript session σ.1.val
  | .tokenInput session => parsedSession (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      transcript session σ.1.val
  | _ => false

/-- Under alignment, a stopped address is a stable stopped address. -/
theorem stableStop_of_stopRequest (σ : Session budget) (transcript : List Entry) (handles : List Nat) (request : Request)
    (ranked : Ranked handles) (stopped : stopRequest σ transcript handles request = true) : stableStop σ transcript request = true := by
  match request, stopped with
  | .beacon index .kem, stopped =>
      simp only [stopRequest, decide_eq_true_eq] at stopped
      simp only [stableStop, decide_eq_true_eq]
      exact (ranked index _ stopped).symm
  | .tokenRoot session, stopped => exact stopped
  | .tokenInput session, stopped => exact stopped

/-- A stable stopped address stays stopped when the transcript is extended. -/
theorem stableStop_prefix (σ : Session budget) (transcript extended : List Entry) (request : Request)
    (grows : transcript <+: extended) (stopped : stableStop σ transcript request = true) : stableStop σ extended request = true := by
  match request, stopped with
  | .beacon index .kem, stopped => exact stopped
  | .tokenRoot session, stopped => exact parsedSession_prefix _ _ _ _ _ grows stopped
  | .tokenInput session, stopped => exact parsedSession_prefix _ _ _ _ _ grows stopped

end rule

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession_unique

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.link_parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.link_parsed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.stopRequest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.stopRequest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.Ranked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.Ranked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop_of_stopRequest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop_of_stopRequest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule.stableStop_prefix
