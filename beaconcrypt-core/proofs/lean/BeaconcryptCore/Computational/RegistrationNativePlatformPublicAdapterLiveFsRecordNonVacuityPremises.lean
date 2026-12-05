-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto
/-! Premises of the live forward-secrecy record endpoint on the F-WP37b positive-control setup (F-WP35b, step 1).

The live record endpoint `record_lor` (and its resource form) will assume, besides plain data, that the KEM's decapsulation is a pure function, that the key-derivation source computes its outputs with the setup's HMAC, that the adversary makes at most the budgeted number of public queries of each class and at most `qRead` live reads, and, for the resource form, a list of cost bounds for the platform. A theorem whose assumptions never hold together on a run where its event happens would say nothing. F-WP37b showed that the endpoint's eligibility event has positive probability on an honest fixture run of the literal record game (`LiveFsReachabilityControls.eligible_positive_b2s` and `_s2b`). This module proves every one of these assumptions on exactly that setup: the tagged control configuration at the fixture primitives, the fixture budget, and the two control adversaries (the positive-control client with its one later chain read, and the retained-key continuation client).

- `functional`: the tagged control KEM decapsulates every ciphertext to the fixed tag, a pure function.
- `correct`: the control source is fully correct for its HMAC (`LiveDisclosureControlCrypto.full_correct`).
- `control_respects_reads`, `control_respects`, `retained_respects`: the control adversaries stay within the fixture budget for every public query class, on every reply path; the positive-control client makes one live read and the retained-key client one live read, so the read cap is `qRead = 1`. In general the control client with a read schedule makes at most as many reads as the schedule has entries.
- `allocation`, `generation`, `signing`, `keygenBound`, `encapBound`, `registrationBound`, `peerBound`, `bytesBound`, `packetsBound`: every cost premise of the resource certificate holds with every cap zero, because the control generator, signer, KEM and reservations are deterministic and make no oracle query.
- `record_premises` bundles all of them, and `positive_link` restates the F-WP37b positive control on the record game whose root-correctness argument is the root part of `record_premises.correct`, so the premises and the positive event live on one setup.

Nothing here refers to the endpoint itself, and the primitives are deliberately insecure: no small advantage is asserted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction LiveRespects publicKind)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureTag fixtureHmac fixtureBudget testPosition
  laterReads game)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun (retainedAdversary continuation ordinaryPart)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence (emitReads)
open RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave (interleave)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (warmup warmupCount)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request
private abbrev Full := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P

/-! ### Generic query counting -/

/-- The budget class of a public query. -/
private def fullClass (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) : Fin 14 :=
  RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query)

/-- One query of class `c` costs one unit of the class-`kind` budget exactly when `c = kind`. -/
private def ind (c kind : Fin 14) : Nat := if c = kind then 1 else 0

private theorem skip {ι α : Type} {spec : OracleSpec ι} (p : ι → Prop) [DecidablePred p] (t : ι)
    (mx : spec t → OracleComp spec α) (n : Nat) (ht : ¬ p t) (rest : ∀ u, (mx u).IsQueryBoundP p n) :
    (liftM (spec.query t) >>= mx).IsQueryBoundP p n := by
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl ht, fun u => by simp only [ht, ↓reduceIte]; exact rest u⟩

private theorem take {ι α : Type} {spec : OracleSpec ι} (p : ι → Prop) [DecidablePred p] (t : ι)
    (mx : spec t → OracleComp spec α) (n : Nat) (ht : p t) (rest : ∀ u, (mx u).IsQueryBoundP p n) :
    (liftM (spec.query t) >>= mx).IsQueryBoundP p (n + 1) := by
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (Nat.succ_pos n), fun u => by simp only [ht, ↓reduceIte, Nat.add_sub_cancel]; exact rest u⟩

private theorem step {ι α : Type} {spec : OracleSpec ι} (cls : ι → Fin 14) (kind c : Fin 14) (t : ι)
    (hc : cls t = c) (mx : spec t → OracleComp spec α) (m : Nat)
    (rest : ∀ u, (mx u).IsQueryBoundP (fun q => cls q = kind) m) :
    (liftM (spec.query t) >>= mx).IsQueryBoundP (fun q => cls q = kind) (ind c kind + m) := by
  by_cases h : c = kind
  · rw [show ind c kind + m = m + 1 by simp only [ind, h, ↓reduceIte]; omega]
    exact take _ t mx m (hc.trans h) rest
  · rw [show ind c kind + m = m by simp only [ind, h, ↓reduceIte]; omega]
    exact skip _ t mx m (fun h' => h (hc.symm.trans h')) rest

private theorem last {ι : Type} {spec : OracleSpec ι} (cls : ι → Fin 14) (kind c : Fin 14) (t : ι)
    (hc : cls t = c) :
    (liftM (spec.query t) : OracleComp spec _).IsQueryBoundP (fun q => cls q = kind) (ind c kind) := by
  rw [isQueryBoundP_query_iff]
  intro h
  simp only [ind, ← hc, h, ↓reduceIte, Nat.one_pos]

private theorem never {ι α : Type} {spec : OracleSpec ι} (oa : OracleComp spec α) (n : Nat) :
    oa.IsQueryBoundP (fun _ => False) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure _ => trivial
  | query_bind query continuation ih =>
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl not_false, fun reply => ih reply _⟩

/-- Ordinary commands keep their class when embedded into the mode interface. -/
private theorem mode_bound {α : Type} (kind : Fin 14) (work : OracleComp (Ordinary .P) α) (m : Nat)
    (h : work.IsQueryBoundP (fun q => fullClass (.inl q) = kind) m) :
    (simulateQ (modeEmbed .P) work).IsQueryBoundP (fun q => fullClass q = kind) m :=
  RawCtxSourceOpen.simulate_bound _ _ _ work m h fun query => by
    simp only [modeEmbed]
    rw [isQueryBoundP_query_iff]
    intro hq
    split_ifs
    exact Nat.one_pos

private theorem public_inl (kind : Fin 14) (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) :
    publicKind kind (.inl query) = true ↔ fullClass query = kind := by
  simp only [publicKind, fullClass, decide_eq_true_eq]

/-- Public queries keep their class when embedded into the live-disclosure interface. -/
private theorem embed_public {α : Type} (kind : Fin 14) (work : OracleComp Full α) (m : Nat)
    (h : work.IsQueryBoundP (fun q => fullClass q = kind) m) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed (source := control) (KemSK := Unit) .P)
      work).IsQueryBoundP (fun q => publicKind kind q = true) m :=
  RawCtxSourceOpen.simulate_bound _ _ _ work m h fun query => by
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed]
    rw [isQueryBoundP_query_iff]
    intro hq
    split_ifs with hp
    · exact Nat.one_pos
    · exact absurd ((public_inl kind query).mp hq) hp

/-- An embedded public program makes no live read. -/
private theorem embed_reads {α : Type} (work : OracleComp Full α) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed (source := control) (KemSK := Unit) .P)
      work).IsQueryBoundP (fun q => q.isRight = true) 0 :=
  RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ work 0 (never work 0) fun query => by
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed, isQueryBoundP_query_iff]
    simp

/-! ### Inserted reads -/

/-- The fixture read schedule: the requests of the entries at a boundary, in list order. -/
private def schedule (reads : List (Nat × Request)) (cursor : Nat) : List Request :=
  reads.filterMap fun entry => if entry.1 = cursor then some entry.2 else none

/-- The number of schedule entries at or after a boundary. -/
private def tail (reads : List (Nat × Request)) (cursor : Nat) : Nat :=
  (reads.filter fun entry => decide (cursor ≤ entry.1)).length

private theorem schedule_tail (reads : List (Nat × Request)) (cursor : Nat) :
    (schedule reads cursor).length + tail reads (cursor + 1) = tail reads cursor := by
  induction reads with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨k, request⟩
      simp only [schedule, tail, List.filterMap_cons, List.filter_cons] at ih ⊢
      by_cases same : k = cursor
      · subst same
        simp only [↓reduceIte, le_refl, decide_true, List.length_cons, show ¬ k + 1 ≤ k by omega, decide_false,
          Bool.false_eq_true]
        omega
      · by_cases later : cursor + 1 ≤ k
        · simp only [same, later, show cursor ≤ k by omega, ↓reduceIte, decide_true, List.length_cons]
          omega
        · simp only [same, later, show ¬ cursor ≤ k by omega, ↓reduceIte, decide_false, Bool.false_eq_true]
          omega

private theorem tail_zero (reads : List (Nat × Request)) : tail reads 0 = reads.length := by
  simp [tail]

private theorem emit_public (kind : Fin 14) (requests : List Request) (n : Nat) :
    (emitReads (base := Full) requests).IsQueryBoundP (fun q => publicKind kind q = true) n := by
  induction requests with
  | nil => simp [emitReads]
  | cons request rest ih =>
      exact skip _ _ _ n (by simp [publicKind]) fun _ => ih

private theorem emit_reads (requests : List Request) :
    (emitReads (base := Full) requests).IsQueryBoundP (fun q => q.isRight = true) requests.length := by
  induction requests with
  | nil => simp [emitReads]
  | cons request rest ih =>
      exact take _ _ _ rest.length rfl fun _ => ih

/-- Inserted reads add no public query. -/
private theorem interleave_public (kind : Fin 14) (before atReturn : Nat → List Request) {α : Type}
    (work : OracleComp Full α) (cursor m : Nat) (h : work.IsQueryBoundP (fun q => fullClass q = kind) m) :
    (interleave before atReturn work cursor).IsQueryBoundP (fun q => publicKind kind q = true) m := by
  induction work using OracleComp.inductionOn generalizing cursor m with
  | pure value =>
      simp only [interleave, OracleComp.construct_pure]
      exact (isQueryBoundP_bind (m := 0) (emit_public kind _ 0) fun _ _ => by simp).mono (by omega)
  | query_bind query next ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      simp only [interleave, OracleComp.construct_query_bind]
      refine (isQueryBoundP_bind (m := m) (emit_public kind _ 0) fun _ _ => ?_).mono (by omega)
      by_cases counted : fullClass query = kind
      · have positive := h.1.resolve_left (not_not.mpr counted)
        rw [show m = (m - 1) + 1 by omega]
        refine take _ _ _ (m - 1) ((public_inl kind query).mpr counted) fun reply => ?_
        have rest := h.2 reply
        simp only [counted, ↓reduceIte] at rest
        exact ih reply (cursor + 1) (m - 1) rest
      · refine skip _ _ _ m (fun hp => counted ((public_inl kind query).mp hp)) fun reply => ?_
        have rest := h.2 reply
        simp only [counted, ↓reduceIte] at rest
        exact ih reply (cursor + 1) m rest

/-- The fixture schedule inserts at most as many reads as it has entries at or after the current boundary. -/
private theorem interleave_reads (reads : List (Nat × Request)) {α : Type} (work : OracleComp Full α) (cursor : Nat) :
    (interleave (schedule reads) (schedule reads) work cursor).IsQueryBoundP (fun q => q.isRight = true)
      (tail reads cursor) := by
  induction work using OracleComp.inductionOn generalizing cursor with
  | pure value =>
      simp only [interleave, OracleComp.construct_pure]
      have split := schedule_tail reads cursor
      exact (isQueryBoundP_bind (m := 0) (emit_reads (schedule reads cursor)) fun _ _ => by simp).mono (by omega)
  | query_bind query next ih =>
      simp only [interleave, OracleComp.construct_query_bind]
      rw [← schedule_tail reads cursor]
      exact isQueryBoundP_bind (emit_reads (schedule reads cursor)) fun _ _ =>
        skip _ _ _ _ (by simp) fun reply => ih reply (cursor + 1)

/-! ### The control clients -/

private theorem prefix_bound (kind : Fin 14) (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    (RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.prefixClient edPin mlPin keyId).IsQueryBoundP
      (fun q => fullClass (.inl q) = kind) (ind 1 kind + (ind 2 kind + (ind 3 kind + ind 4 kind))) := by
  unfold RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.prefixClient
  refine step (fun q => fullClass (.inl q)) kind 1 _ rfl _ _ fun created => ?_
  rcases created with _ | owner
  · simp
  refine step (fun q => fullClass (.inl q)) kind 2 _ rfl _ _ fun bundled => ?_
  rcases bundled with _ | raw
  · simp
  dsimp only
  by_cases fits : raw.length ≤ Usize.max
  · simp only [fits, ↓reduceDIte]
    refine step (fun q => fullClass (.inl q)) kind 3 _ rfl _ _ fun accepted => ?_
    rcases accepted with _ | session
    · simp
    exact last (fun q => fullClass (.inl q)) kind 4 _ rfl
  · simp [fits]

private theorem finish_bound (kind : Fin 14) (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient edPin mlPin keyId).IsQueryBoundP
      (fun q => fullClass (.inl q) = kind) ((ind 1 kind + (ind 2 kind + (ind 3 kind + ind 4 kind))) + ind 5 kind) := by
  unfold RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient
  refine isQueryBoundP_bind (prefix_bound kind edPin mlPin keyId) fun response _ => ?_
  rcases response with _ | response
  · simp
  dsimp only
  by_cases fits : response.serialized.length ≤ Usize.max
  · simp only [fits, ↓reduceDIte]
    exact last (fun q => fullClass (.inl q)) kind 5 _ rfl
  · simp [fits]

private theorem beacon_loop_bound (kind : Fin 14) (index : Nat) (plaintext : Slice U8) (count : Nat) :
    (publicBeaconLoop index plaintext count).IsQueryBoundP (fun q => fullClass (.inl q) = kind) (count * ind 10 kind) := by
  induction count with
  | zero => simp [publicBeaconLoop]
  | succ count ih =>
      rw [publicBeaconLoop, Nat.succ_mul]
      exact isQueryBoundP_bind ih fun _ _ => last (fun q => fullClass (.inl q)) kind 10 _ rfl

private theorem server_loop_bound (kind : Fin 14) (kid : U64) (plaintext : Slice U8) (count : Nat) :
    (publicServerLoop kid plaintext count).IsQueryBoundP (fun q => fullClass (.inl q) = kind) (count * ind 8 kind) := by
  induction count with
  | zero => simp [publicServerLoop]
  | succ count ih =>
      rw [publicServerLoop, Nat.succ_mul]
      exact isQueryBoundP_bind ih fun _ _ => last (fun q => fullClass (.inl q)) kind 8 _ rfl

/-- The class of the tested sender's ordinary send. -/
private def sendClass : Direction → Fin 14
  | .beaconToServer => 10
  | .serverToBeacon => 8

/-- The class of the opposite role's raw receive. -/
private def rawClass : Direction → Fin 14
  | .beaconToServer => 9
  | .serverToBeacon => 11

private theorem warmup_bound (kind : Fin 14) (d : Direction) (position : U64) :
    (warmup d position).IsQueryBoundP (fun q => fullClass (.inl q) = kind) (warmupCount d position * ind (sendClass d) kind) := by
  cases d
  · exact beacon_loop_bound kind _ _ _
  · exact server_loop_bound kind _ _ _

/-- Per-class query count of the control client. -/
private def clientBound (d : Direction) (kind : Fin 14) : Nat :=
  ((ind 1 kind + (ind 2 kind + (ind 3 kind + ind 4 kind))) + ind 5 kind) +
    (warmupCount d (testPosition d) * ind (sendClass d) kind + ind 12 kind)

private theorem client_bound (kind : Fin 14) (d : Direction) (publication : RegistrationNativeExperiment.Public) :
    (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client d (testPosition d) publication).IsQueryBoundP
      (fun q => fullClass q = kind) (clientBound d kind) := by
  unfold RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client
  refine isQueryBoundP_bind (mode_bound kind _ _ (finish_bound kind _ _ _)) fun finished _ => ?_
  rcases finished with _ | _
  · simp
  exact isQueryBoundP_bind (mode_bound kind _ _ (warmup_bound kind d _)) fun _ _ => last fullClass kind 12 _ rfl

private theorem control_eq (d : Direction) (reads : List (Nat × Request)) (publication : RegistrationNativeExperiment.Public) :
    RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d (testPosition d) reads publication =
      interleave (schedule reads) (schedule reads)
        (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client d (testPosition d) publication) 0 :=
  rfl

private theorem control_public (kind : Fin 14) (d : Direction) (reads : List (Nat × Request))
    (publication : RegistrationNativeExperiment.Public) :
    (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d (testPosition d) reads publication).IsQueryBoundP
      (fun q => publicKind kind q = true) (clientBound d kind) := by
  rw [control_eq]
  exact interleave_public kind _ _ _ 0 _ (client_bound kind d publication)

private theorem control_cap (d : Direction) (kind : Fin 14) : clientBound d kind ≤ fixtureBudget.cap kind := by
  cases d <;> fin_cases kind <;> decide

private theorem ordinary_bound (kind : Fin 14) (d : Direction) :
    (ordinaryPart d).IsQueryBoundP (fun q => fullClass (.inl q) = kind) (ind (sendClass d) kind + ind (rawClass d) kind) := by
  cases d
  · simp only [ordinaryPart]
    refine step (fun q => fullClass (.inl q)) kind (sendClass .beaconToServer) _ rfl _ _ fun sent => ?_
    rcases sent with _ | message
    · simp
    dsimp only
    by_cases fits : message.ciphertext.length ≤ Usize.max
    · simp only [fits, ↓reduceDIte]
      exact (step (fun q => fullClass (.inl q)) kind (rawClass .beaconToServer) _ rfl _ 0 fun _ => by simp).mono (by omega)
    · simp [fits]
  · simp only [ordinaryPart]
    refine step (fun q => fullClass (.inl q)) kind (sendClass .serverToBeacon) _ rfl _ _ fun sent => ?_
    rcases sent with _ | message
    · simp
    dsimp only
    by_cases fits : message.ciphertext.length ≤ Usize.max
    · simp only [fits, ↓reduceDIte]
      exact (step (fun q => fullClass (.inl q)) kind (rawClass .serverToBeacon) _ rfl _ 0 fun _ => by simp).mono (by omega)
    · simp [fits]

private theorem continuation_public (kind : Fin 14) (d : Direction) :
    (continuation d).IsQueryBoundP (fun q => publicKind kind q = true) (ind (sendClass d) kind + ind (rawClass d) kind) := by
  unfold continuation
  refine (isQueryBoundP_bind (m := 0) (embed_public kind _ _ (mode_bound kind _ _ (ordinary_bound kind d))) fun _ _ => ?_).mono
    (by omega)
  exact skip _ _ _ 0 (by simp [publicKind]) fun _ => by simp

private theorem continuation_reads (d : Direction) :
    (continuation d).IsQueryBoundP (fun q => q.isRight = true) 1 := by
  unfold continuation
  exact (isQueryBoundP_bind (m := 1) (embed_reads _) fun _ _ => take _ _ _ 0 rfl fun _ => by simp).mono (by omega)

private theorem retained_cap (d : Direction) (kind : Fin 14) :
    clientBound d kind + (ind (sendClass d) kind + ind (rawClass d) kind) ≤ fixtureBudget.cap kind := by
  cases d <;> fin_cases kind <;> decide

/-! ### Public premises -/

/-- The control adversary with any read schedule respects the fixture budget on every public query class, and makes at most as many live reads as the schedule has entries. -/
theorem control_respects_reads (d : Direction) (reads : List (Nat × Request))
    (publication : RegistrationNativeExperiment.Public) :
    LiveRespects .P fixtureBudget reads.length
      (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d (testPosition d) reads publication) := by
  refine ⟨fun kind => (control_public kind d reads publication).mono (control_cap d kind), ?_⟩
  rw [control_eq, ← tail_zero]
  exact interleave_reads reads _ 0

/-- The positive-control adversary of F-WP37b (one later read of the sender's chain after the Test) respects the fixture budget and the read cap one. -/
theorem control_respects (d : Direction) (publication : RegistrationNativeExperiment.Public) :
    LiveRespects .P fixtureBudget 1
      (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d (testPosition d) (laterReads d) publication) :=
  control_respects_reads d (laterReads d) publication

/-- The retained-key adversary of F-WP37b (the control client, one more send, the opposite raw receive and one skipped-key read) respects the fixture budget and the read cap one. -/
theorem retained_respects (d : Direction) (publication : RegistrationNativeExperiment.Public) :
    LiveRespects .P fixtureBudget 1 (retainedAdversary d publication) := by
  unfold retainedAdversary
  refine ⟨fun kind => ?_, ?_⟩
  · exact (isQueryBoundP_bind (control_public kind d [] publication) fun _ _ => continuation_public kind d).mono
      (retained_cap d kind)
  · exact (isQueryBoundP_bind (control_respects_reads d [] publication).2 fun _ _ => continuation_reads d).mono
      (by simp)


/-- Functional decapsulation of the tagged control KEM: decapsulation returns the fixed tag for every key and ciphertext, a pure function. -/
def functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation (taggedSetup fixtureTag fixtureHmac).kem where
  result _ _ := some fixtureTag
  exact _ _ := rfl

/-- Full source correctness of the control key-derivation source for the setup's HMAC. -/
theorem correct :
    PqxdhFullSecretInputKdf.SourceFullCorrect (taggedSetup fixtureTag fixtureHmac).source (taggedSetup fixtureTag fixtureHmac).hmac :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.full_correct fixtureHmac

/-- The zero external caps: the control reservations make no oracle query. -/
def zeroCaps : RegistrationNativePlatformPublicExternalCaps.Caps := ⟨0, 0, 0, 0⟩

/-- The control configuration's join allocation is its frame reservation. -/
theorem allocation :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    ∀ buffer capacity, (Tagged fixtureTag fixtureHmac).allocateJoin buffer capacity =
        (Tagged fixtureTag fixtureHmac).reserveFrame capacity.val :=
  fun _ _ => rfl

/-- The control identity generator makes no oracle query. -/
theorem generation : (control).generate.IsTotalQueryBound 0 := by
  simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source]

/-- The control signer makes no oracle query. -/
theorem signing : ∀ key request, ((control).sign key request).IsTotalQueryBound 0 := fun _ _ => by
  simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source]

/-- The tagged control KEM's key generation makes no oracle query. -/
theorem keygenBound :
    (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl (taggedSetup fixtureTag fixtureHmac).baseImpl)
      (taggedSetup fixtureTag fixtureHmac).kem.keygen).IsTotalQueryBound 0 := by
  simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.kem]

/-- The tagged control KEM's encapsulation makes no oracle query. -/
theorem encapBound :
    ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl (taggedSetup fixtureTag fixtureHmac).baseImpl)
      ((taggedSetup fixtureTag fixtureHmac).kem.encaps key)).IsTotalQueryBound 0 := fun _ => by
  simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.kem]

/-- The control registration reservation makes no oracle query. -/
theorem registrationBound :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    ∀ previous, ((Tagged fixtureTag fixtureHmac).reserveRegistration.run previous).IsTotalQueryBound zeroCaps.registration := by
  simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration]

/-- The control peer reservation makes no oracle query. -/
theorem peerBound :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    ∀ previous, ((Tagged fixtureTag fixtureHmac).reservePeer.run previous).IsTotalQueryBound zeroCaps.peer := by
  simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration]

/-- The control frame reservation makes no oracle query. -/
theorem bytesBound :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    ∀ amount previous, (((Tagged fixtureTag fixtureHmac).reserveFrame amount).run previous).IsTotalQueryBound zeroCaps.bytes := by
  simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration]

/-- The control packet reservation makes no oracle query. -/
theorem packetsBound :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    ∀ amount previous, (((Tagged fixtureTag fixtureHmac).reservePackets amount).run previous).IsTotalQueryBound zeroCaps.packet := by
  simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration]

/-! ### The bundle and the non-vacuity link -/

/-- Every premise of the live record endpoint and of its resource form on the F-WP37b positive-control setup (tagged control configuration at the fixture primitives, fixture budget), for both control adversaries, at read cap `qRead`; the resource parameters are `qGenerate = qSign = qKeygen = qEncap = 0` and `zeroCaps`. -/
structure RecordPremises (qRead : Nat) where
  functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation (taggedSetup fixtureTag fixtureHmac).kem
  correct : PqxdhFullSecretInputKdf.SourceFullCorrect (taggedSetup fixtureTag fixtureHmac).source
    (taggedSetup fixtureTag fixtureHmac).hmac
  controlBounded : ∀ (d : Direction) (publication : RegistrationNativeExperiment.Public), LiveRespects .P fixtureBudget qRead
    (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d (testPosition d) (laterReads d) publication)
  retainedBounded : ∀ (d : Direction) (publication : RegistrationNativeExperiment.Public), LiveRespects .P fixtureBudget qRead
    (retainedAdversary d publication)
  allocation :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    ∀ buffer capacity, (Tagged fixtureTag fixtureHmac).allocateJoin buffer capacity =
        (Tagged fixtureTag fixtureHmac).reserveFrame capacity.val
  generation : (control).generate.IsTotalQueryBound 0
  signing : ∀ key request, ((control).sign key request).IsTotalQueryBound 0
  keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl (taggedSetup fixtureTag fixtureHmac).baseImpl)
    (taggedSetup fixtureTag fixtureHmac).kem.keygen).IsTotalQueryBound 0
  encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl (taggedSetup fixtureTag fixtureHmac).baseImpl)
    ((taggedSetup fixtureTag fixtureHmac).kem.encaps key)).IsTotalQueryBound 0
  registrationBound :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    ∀ previous, ((Tagged fixtureTag fixtureHmac).reserveRegistration.run previous).IsTotalQueryBound zeroCaps.registration
  peerBound :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    ∀ previous, ((Tagged fixtureTag fixtureHmac).reservePeer.run previous).IsTotalQueryBound zeroCaps.peer
  bytesBound :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    ∀ amount previous, (((Tagged fixtureTag fixtureHmac).reserveFrame amount).run previous).IsTotalQueryBound zeroCaps.bytes
  packetsBound :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    ∀ amount previous, (((Tagged fixtureTag fixtureHmac).reservePackets amount).run previous).IsTotalQueryBound zeroCaps.packet

/-- The record-endpoint premises on the F-WP37b positive-control setup at read cap one. -/
def record_premises : RecordPremises 1 where
  functional := functional
  correct := correct
  controlBounded := control_respects
  retainedBounded := retained_respects
  allocation := allocation
  generation := generation
  signing := signing
  keygenBound := keygenBound
  encapBound := encapBound
  registrationBound := registrationBound
  peerBound := peerBound
  bytesBound := bytesBound
  packetsBound := packetsBound

/-- The F-WP37b positive-control game is the live record game on the control setup whose root-correctness argument is the root part of `record_premises.correct`, the argument the endpoint passes. -/
theorem game_eq_record {n : Nat} (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction) :
    game (n := n) bounds d (laterReads d) =
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame (n := n) (Tagged fixtureTag fixtureHmac)
      record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds
      (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d (testPosition d) (laterReads d))
      fixtureBudget (fun _ => true) (fun _ => false) () false :=
  rfl

/-- Non-vacuity link: on the same setup, adversary and budget for which `record_premises` holds, the eligibility event of the live record game has positive probability (F-WP37b `eligible_positive_b2s` and `eligible_positive_s2b`). -/
theorem positive_link {n : Nat} (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    0 < 𝒟[RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame (n := n) (Tagged fixtureTag fixtureHmac)
      record_premises.correct.root objects ensureInit (serverEd fixtureHmac) 0 0#u64 () bounds
      (RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary d (testPosition d) (laterReads d))
      fixtureBudget (fun _ => true) (fun _ => false) () false] {true} := by
  cases d
  · exact RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.eligible_positive_b2s bounds
  · exact RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.eligible_positive_s2b bounds

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.control_respects_reads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.control_respects_reads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.control_respects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.control_respects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.retained_respects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.retained_respects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.functional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.functional

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.correct

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.zeroCaps' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.zeroCaps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.allocation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.allocation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.generation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.generation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.signing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.signing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.keygenBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.keygenBound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.encapBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.encapBound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.registrationBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.registrationBound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.peerBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.peerBound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.bytesBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.bytesBound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.packetsBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.packetsBound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.RecordPremises' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.RecordPremises

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.record_premises' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.record_premises

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.game_eq_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.game_eq_record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.positive_link' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRecordNonVacuityPremises.positive_link
