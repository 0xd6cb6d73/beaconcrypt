-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker
/-! The unfiltered per-slot CTX challenger sets its nonce-reuse flag only after two logged selected seals.

The unfiltered nonce component of the per-slot game (`NonceSource.unfiltered`) raises its private flag exactly when a selected seal request carries a nonce that an earlier selected seal already used. Its used-nonce list changes only on selected seals: coins, public hashes, selected raw openings and known-key calls leave it untouched (`source_frame`). The initial-payload closure forwards a selected seal of the frontend as exactly that one challenger query, and every other closure request (masked backend, World, nonselected CTX calls) issues no selected seal (`ClosurePublicOnly`).

This module logs the frontend/closure events of `LorNonceSessionsFrontend` inside the private slot tracker (`trackedLogged`) and proves the joint invariant `Charged` between that log and the challenger state for every adaptive program: if the flag is set, the log holds at least two selected seals; if the used-nonce list is nonempty, it holds at least one (`charged`). The log is private analysis state and erases to the original tracker (`tracked_erases`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot WorldSpec)
open RegistrationNativeHiddenInterpreter (Provider)
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish (SealClass seal_private)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (Event frontEvent sealOf sealOf_class)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (logged logged_erases fused_invariant)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
variable {n : Nat} {ι KemSK ProviderState Reader Response A S : Type} {base : OracleSpec ι}

private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT T m X) (before : T) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before :=
  StateT.run_map project work before

private theorem local_frame (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) (query : ReceiveSpec.Domain)
    (free : ¬ AdaptiveCtxQueryBounds.SourceSeal query) (entry : AdaptiveCtxSharedModes.Entry)
    (result : ReceiveSpec.Range query × AdaptiveCtxSharedModes.Entry)
    (supported : result ∈ support ((AdaptiveCtxSharedModes.localImpl true decode crypto key query).run entry)) :
    result.2.1.usedNonces = entry.1.usedNonces := by
  simp only [AdaptiveCtxSharedModes.localImpl, ite_true, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨inner, reached, rfl⟩ := supported
  rcases query with (coin | (hash | input)) | raw
  · simp only [AdaptiveCtxSharedHash.localImpl, mem_support_bind_iff, mem_support_pure_iff] at reached
    obtain ⟨_, _, rfl⟩ := reached
    rfl
  · simp only [AdaptiveCtxSharedHash.localImpl, mem_support_bind_iff, mem_support_pure_iff] at reached
    obtain ⟨_, _, rfl⟩ := reached
    rfl
  · exact (free trivial).elim
  · simp only [AdaptiveCtxSharedHash.localImpl, AdaptiveCtxSharedHash.localRaw] at reached
    cases decoded : decode raw with
    | none =>
      simp only [decoded, mem_support_pure_iff] at reached
      rw [reached]
    | some target =>
      simp only [decoded, mem_support_bind_iff, mem_support_pure_iff] at reached
      obtain ⟨_, _, rfl⟩ := reached
      rfl

/-- Every request other than a selected seal leaves the selected used-nonce list unchanged. -/
theorem source_frame (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) (query : Spec.Domain)
    (free : ¬ SealClass query) (before : SourceState) (result : Spec.Range query × SourceState)
    (supported : result ∈ support ((sourceImpl true decode crypto key query).run before)) :
    result.2.selected.1.usedNonces = before.selected.1.usedNonces := by
  rcases query with selected | known
  · simp only [sourceImpl, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨inner, reached, rfl⟩ := supported
    have projected : inner.1 ∈ support ((AdaptiveCtxSharedModes.localImpl true decode crypto key selected).run before.selected) :=
      support_simulateQ_run'_subset AdaptiveCtxSharedHash.hashImpl _ before.cache (by
        rw [StateT.run'_eq, support_map]
        exact ⟨inner, reached, rfl⟩)
    exact local_frame decode crypto key selected free before.selected inner.1 projected
  · simp only [sourceImpl, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨_, _, rfl⟩ := supported
    rfl

/-- A non-seal request keeps the nonce-reuse flag and the used-nonce list of the unfiltered component. -/
theorem unfiltered_free_query (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) (query : Spec.Domain)
    (free : ¬ SealClass query) (before : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State)
    (result : Spec.Range query × RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key query).run before)) :
    result.2.2 = before.2 ∧ result.2.1.selected.1.usedNonces = before.1.selected.1.usedNonces := by
  have component : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key query =
      sourceImpl true decode crypto key query := by
    rcases query with ((coin | (hash | input)) | raw) | known
    · rfl
    · rfl
    · exact (free trivial).elim
    · rfl
    · rfl
  have unused : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.reused query before.1 = false := by
    rcases query with ((coin | (hash | input)) | raw) | known
    · rfl
    · rfl
    · exact (free trivial).elim
    · rfl
    · rfl
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered, StateT.run, support_map, Set.mem_image,
    component] at supported
  obtain ⟨inner, reached, rfl⟩ := supported
  exact ⟨by simp only [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.stamp, unused, Bool.or_false],
    source_frame decode crypto key query free before.1 inner reached⟩

/-- A seal-free program keeps the nonce-reuse flag and the used-nonce list, on every supported path. -/
theorem unfiltered_free (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    ∀ (work : OracleComp Spec A), work.IsQueryBoundP SealClass 0 →
      ∀ (before : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State),
      ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key) work).run before),
        result.2.2 = before.2 ∧ result.2.1.selected.1.usedNonces = before.1.selected.1.usedNonces := by
  intro work
  induction work using OracleComp.inductionOn with
  | pure value =>
    intro _ before result member
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at member
    subst member
    exact ⟨rfl, rfl⟩
  | query_bind query next ih =>
    intro bounded before result member
    rw [isQueryBoundP_query_bind_iff] at bounded
    have free : ¬ SealClass query := bounded.1.resolve_right (Nat.lt_irrefl 0)
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at member
    obtain ⟨middle, first, later⟩ := member
    have step := unfiltered_free_query decode crypto key query free before middle first
    have rest := ih middle.1 (by simpa only [free, ite_false] using bounded.2 middle.1) middle.2 result later
    exact ⟨rest.1.trans step.1, rest.2.trans step.2⟩

/-- A selected seal raises the flag exactly when its nonce was already used. -/
theorem unfiltered_seal (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State)
    (result : Spec.Range (.inl (.inl (.inr (.inr input)))) × RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key
      (.inl (.inl (.inr (.inr input))))).run before)) :
    result.2.2 = (before.2 || decide (input.nonce ∈ before.1.selected.1.usedNonces)) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨inner, _, rfl⟩ := supported
  rfl

/-- The joint invariant of the private event log and the unfiltered challenger. -/
def Charged (log : List (Event n)) (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) : Prop :=
  (state.2 = true → 2 ≤ log.countP Event.isSeal) ∧ (state.1.selected.1.usedNonces ≠ [] → 1 ≤ log.countP Event.isSeal)

/-- The private slot tracker over the event-logging closure. -/
def trackedLogged (close : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (StateT S (OracleComp base))) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK) (StateT ((S × List (Event n)) × Tracker n) (OracleComp base)) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler (logged frontEvent close)

/-- The private event log erases to the original private tracker on every adaptive program and every supported outcome. -/
theorem tracked_erases (close : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (StateT S (OracleComp base)))
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK) A)
    (state : S) (log : List (Event n)) (tracker : Tracker n) :
    Prod.map id (fun state : (S × List (Event n)) × Tracker n => (state.1.1, state.2)) <$>
        (simulateQ (trackedLogged close) work).run ((state, log), tracker) =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler close) work).run (state, tracker) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ (fun state : (S × List (Event n)) × Tracker n => (state.1.1, state.2))
    (fun query before => by
      cases query with
      | inl query =>
        simp only [trackedLogged, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler, logged, StateT.run,
          Functor.map_map, Prod.map_def, id_eq]
      | inr active => rfl) work ((state, log), tracker)

variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce)
local notation "close" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces

/-- Every closure request other than a forwarded selected seal issues no selected seal. -/
private theorem close_free (query : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain)
    (notSeal : ∀ c, query = .inr (.inr c) → ¬ SealClass c)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((close query).run before).IsQueryBoundP SealClass 0 := by
  rcases query with backend | (world | c)
  · exact (RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.backend_bound setup codec route wire sign seed scalar
      candidate provider nonces backend before).of_imp seal_private
  · exact (RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.world_bound setup codec route world before).of_imp
      seal_private
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.ctx, StateT.run]
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (notSeal c rfl), fun _ => isQueryBoundP_pure _ _ _⟩

/-- One closure request preserves the joint invariant of the private log and the challenger. -/
private theorem close_charged (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (log : List (Event n))
    (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) (holds : Charged log state)
    (result : ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Range query ×
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) ×
      RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
      ((close query).run before)).run state)) :
    Charged (log ++ (frontEvent query result.1.1).toList) result.2 := by
  by_cases sealed : ∃ input, query = .inr (.inr (.inl (.inl (.inr (.inr input)))))
  · obtain ⟨input, rfl⟩ := sealed
    have unfolded : (close (.inr (.inr (.inl (.inl (.inr (.inr input))))))).run before =
        (do
          let answer ← (Spec.query (.inl (.inl (.inr (.inr input)))) : OracleComp Spec _)
          pure (answer, (before.1, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeCtx
            (.inl (.inl (.inr (.inr input)))) answer before.2))) := rfl
    rw [unfolded] at supported
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
      mem_support_pure_iff] at supported
    obtain ⟨middle, first, rfl⟩ := supported
    have raised := unfiltered_seal decode crypto key input state middle first
    have extra : (log ++ (frontEvent (n := n) (KemSK := KemSK) (.inr (.inr (.inl (.inl (.inr (.inr input)))))) middle.1).toList).countP
        Event.isSeal = log.countP Event.isSeal + 1 := by
      simp only [frontEvent, sealOf, Option.map_some, Option.toList_some, List.countP_append, List.countP_cons, List.countP_nil,
        Event.isSeal, ite_true, Nat.zero_add]
    rw [Charged, extra]
    refine ⟨fun bad => ?_, fun _ => by omega⟩
    rw [raised] at bad
    rcases Bool.or_eq_true_iff.mp bad with earlier | used
    · have := holds.1 earlier
      omega
    · have nonempty : state.1.selected.1.usedNonces ≠ [] := List.ne_nil_of_mem (of_decide_eq_true used)
      have := holds.2 nonempty
      omega
  · have notSeal : ∀ c, query = .inr (.inr c) → ¬ SealClass c := by
      intro c same sealedClass
      subst same
      rcases c with ((coin | (hash | input)) | raw) | known
      · exact sealedClass
      · exact sealedClass
      · exact sealed ⟨input, rfl⟩
      · exact sealedClass
      · exact sealedClass
    have kept := unfiltered_free decode crypto key _ (close_free setup codec route wire sign seed scalar candidate provider nonces
      query notSeal before) state result supported
    have quiet : (frontEvent query result.1.1).toList.countP Event.isSeal = 0 := by
      rcases query with (nonmaterial | message) | (world | c)
      · rfl
      · rfl
      · rfl
      · simp only [frontEvent]
        cases carried : sealOf c with
        | none => rfl
        | some input =>
          exact (notSeal _ rfl (sealOf_class c input carried)).elim
    rw [Charged, List.countP_append, quiet, Nat.add_zero, kept.1, kept.2]
    exact holds

/-- For every adaptive frontend program under the private logged tracker, the challenger flag is only set after two logged selected seals. -/
theorem charged (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK) A)
    (before : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × List (Event n)) × Tracker n)
    (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) (holds : Charged before.1.2 state) :
    ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
      ((simulateQ (trackedLogged close) work).run before)).run state), Charged result.1.2.1.2 result.2 := by
  apply fused_invariant (trackedLogged close) _ (fun inner outer => Charged inner.1.2 outer) _ work before state holds
  intro query inner outer invariant result member
  cases query with
  | inr active =>
    have unfolded : (trackedLogged close (.inr active)).run inner = pure ((), (inner.1, { inner.2 with active := active })) := rfl
    rw [unfolded, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at member
    subst member
    exact invariant
  | inl query =>
    have unfolded : (trackedLogged close (.inl query)).run inner =
        (fun result => (result.1, ((result.2, inner.1.2 ++ (frontEvent query result.1).toList),
          RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.annotate query result.1 inner.2))) <$>
          (close query).run inner.1.1 := by
      simp only [trackedLogged, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler, logged, StateT.run,
        Functor.map_map]
    rw [unfolded, simulateQ_map, StateT.run_map, support_map] at member
    obtain ⟨middle, reached, rfl⟩ := member
    exact close_charged setup codec route wire sign seed scalar candidate provider nonces decode crypto key query inner.1.1 inner.1.2
      outer invariant middle reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.source_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.source_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.unfiltered_free_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.unfiltered_free_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.unfiltered_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.unfiltered_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.unfiltered_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.unfiltered_seal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.Charged' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.Charged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.trackedLogged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.trackedLogged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.tracked_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.tracked_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.charged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.charged
