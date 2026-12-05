-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton
/-! Stop normalisation of the live forward-secrecy record share for session coordinate `σ`.

`stoppedShare σ winning` runs the actual initialized record profile in mode P with the stopped handler of `LiveFsStopHandler` and decides the share event of `σ` (`LiveFsSkeleton.shareDecision`) together with the absence of the stop flag. `share_unflagged` shows that the share event is false on every outcome in which a read at a stable stopped address of `σ` returned a value, under owner/KEM alignment of the current native state and of every test snapshot (`RosterInv`): a stopped KEM read is a read of the witness owner, since the witness owner holds creation `σ.2` in the head snapshot, and a stopped token read is a read of the witness token, by `parsedSession_unique` and `link_parsed`. `share_stopped_run` combines this with the until-bad coupling of the ghost and stopped handlers (`InitialPayloadUntilBad.program_good`) and with ghost erasure. `stopped_share_of_laws` gives `𝒟[shareGame σ w] {true} = 𝒟[stoppedShare σ w] {true}` from `Laws`: an invariant of the actual record handler that implies `RosterInv`, holds at the initialized state and is kept by every query, together with growth of every lower-query callback (`Grows`: ledger transcript extended, read history unchanged). The laws are per-query support facts of the actual record handler, not assumptions on the experiment; they are discharged for the actual source in a separate module. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop
open PqxdhDeploymentInterface (Budget Entry)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session)
open BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule
open BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler

private theorem bind_true {X : Type} (prior : ProbComp X) (left right : X → ProbComp Bool)
    (pointwise : ∀ x ∈ support prior, 𝒟[left x] {true} = 𝒟[right x] {true}) :
    𝒟[prior >>= left] {true} = 𝒟[prior >>= right] {true} := by
  simp only [← prEvent_eq_evalDist_singleton _ true] at pointwise ⊢
  simp only [prEvent_bind_eq_tsum]
  refine tsum_congr fun x => ?_
  by_cases supported : x ∈ support prior
  · rw [pointwise x supported]
  · simp only [prEvent_eq_zero_of_not_mem_support _ supported, zero_mul]

/-! ### Soundness and the stopped share -/

section Record
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel (State Spec Trace)
variable {budget : Budget}
variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)


/-- Owner/KEM alignment of the current native state and of every test snapshot. -/
def RosterInv (state : State (n := n) configuration created credential) : Prop :=
  Ranked (roster (nativeOf (n := n) configuration created credential state.2)) ∧
    ∀ snapshot ∈ state.2.2, Ranked (roster (RegistrationNativePlatformPublicAdapterLiveFsWitness.native configuration created credential snapshot))

/-- Growth of one lower-query callback: the public ledger transcript is extended and the read history is unchanged. -/
def Grows (before after : State (n := n) configuration created credential) : Prop :=
  before.1.ledger.transcript <+: after.1.ledger.transcript ∧
    (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential after.2).observations =
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential before.2).observations

/-- Some read that returned a value is at a stable stopped address of `σ` for the current transcript. -/
def Witnessed (σ : Session budget) (state : State (n := n) configuration created credential) : Prop :=
  ∃ entry ∈ (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential state.2).observations,
    entry.2.2.isSome = true ∧ stableStop σ state.1.ledger.transcript entry.2.1 = true

/-- Per-query laws of the original record handler under some invariant that implies `RosterInv`: lower-query callbacks keep the invariant and grow (`Grows`), reads keep the invariant. -/
structure Laws (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode) where
  Inv : State (n := n) configuration created credential → Prop
  roster_inv : ∀ state, Inv state → RosterInv configuration created credential state
  step : ∀ query before, Inv before → ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
    configuration created credential correct serverKid bounds mode (.inl query)).run before), Inv result.2 ∧ Grows configuration created credential before result.2
  read_step : ∀ request before, Inv before → ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler
    configuration created credential correct serverKid bounds mode (.inr request)).run before), Inv result.2

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The share event of `σ` is false on every outcome in which a read at an address stopped for `σ` returned a value, provided the KEM roster has no repeated handle and extends every snapshot roster. -/
theorem share_unflagged (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (σ : Session budget) (winning : Bool)
    (publication : RegistrationNativeExperiment.Public) (value : Value) (state : State (n := n) configuration created credential)
    (rostered : RosterInv configuration created credential state) (witnessed : Witnessed configuration created credential σ state) :
    RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision (n := n) configuration budget filter guess σ winning created credential
      publication (value, state) = false := by
  by_contra hit
  have chosen : RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision (n := n) configuration budget filter guess σ winning
      created credential publication (value, state) = true := by simpa using hit
  simp only [RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision,
    RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord, decide_eq_true_eq] at chosen
  obtain ⟨τ, session, chosen⟩ := chosen
  have eligible : RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.witness configuration created credential budget) filter τ (value, state.1) state.2
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential state.2) = true := by
    cases winning
    · simpa using chosen
    · exact RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt_eligibleAt _ filter guess τ _ _ _ (by simpa using chosen)
  obtain ⟨_, _, w, found, target, fresh⟩ := (RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_iff _ filter τ _ _ _).mp eligible
  obtain ⟨entry, member, returned, stop⟩ := witnessed
  have allowed := fresh.1 entry member returned
  rcases entry with ⟨position, request, reply⟩
  dsimp only at allowed stop
  have coordinates : w.target.session = σ := by rw [target]; exact session
  cases request with
  | beacon index field =>
    cases field with
    | prekey => simp [stableStop] at stop
    | oneTime => simp [stableStop] at stop
    | kem =>
      simp only [stableStop, decide_eq_true_eq] at stop
      obtain ⟨snapshot, _, head, _, _, owned, _⟩ :=
        RegistrationNativePlatformPublicAdapterLiveFsWitness.linkage_selection configuration created credential budget (value, state.1)
          state.2 _ w found
      have present : snapshot ∈ state.2.2 := List.mem_of_mem_head? head
      have owner := rostered.2 snapshot present w.owner _ owned
      rw [coordinates] at owner
      exact allowed.1 (by rw [stop, owner])
  | tokenRoot handle =>
    simp only [stableStop] at stop
    obtain ⟨snapshot, _, _, linked, _, _, linkFound, accepted, _, _, _, _, tokens, _, _⟩ :=
      RegistrationNativePlatformPublicAdapterLiveFsWitness.witness_spec configuration created credential budget (value, state.1) state.2 _ w found
    simp only [RegistrationNativePlatformPublicAdapterLiveFsWitness.snapshotLink, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at linkFound
    obtain ⟨tested, _, linkEq⟩ := linkFound
    have parsed := link_parsed _ _ _ _ _ _ _ linked linkEq
    rw [← accepted, coordinates] at parsed
    have same := parsedSession_unique _ _ handle linked.session _ stop parsed
    exact (allowed.2 linked.session (by rw [tokens]; exact List.mem_singleton_self _)).1 (by rw [same])
  | tokenInput handle =>
    simp only [stableStop] at stop
    obtain ⟨snapshot, _, _, linked, _, _, linkFound, accepted, _, _, _, _, tokens, _, _⟩ :=
      RegistrationNativePlatformPublicAdapterLiveFsWitness.witness_spec configuration created credential budget (value, state.1) state.2 _ w found
    simp only [RegistrationNativePlatformPublicAdapterLiveFsWitness.snapshotLink, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at linkFound
    obtain ⟨tested, _, linkEq⟩ := linkFound
    have parsed := link_parsed _ _ _ _ _ _ _ linked linkEq
    rw [← accepted, coordinates] at parsed
    have same := parsedSession_unique _ _ handle linked.session _ stop parsed
    exact (allowed.2 linked.session (by rw [tokens]; exact List.mem_singleton_self _)).2 (by rw [same])
  | identity _ => simp [stableStop] at stop
  | mldsa _ => simp [stableStop] at stop
  | sendChain _ => simp [stableStop] at stop
  | receiveChain _ => simp [stableStop] at stop
  | skipped _ _ => simp [stableStop] at stop

private theorem ghost_sound (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (laws : Laws (n := n) configuration created credential correct serverKid bounds mode) (σ : Session budget)
    (query : (Spec (source := source) (KemSK := KemSK) mode).Domain) (before : State (n := n) configuration created credential × Bool)
    (prior : laws.Inv before.1 ∧ (before.2 = true → Witnessed configuration created credential σ before.1)) :
    ∀ result ∈ support ((ghost (n := n) configuration created credential correct σ serverKid bounds mode query).run before),
      laws.Inv result.2.1 ∧ (result.2.2 = true → Witnessed configuration created credential σ result.2.1) := by
  intro result supported
  cases query with
  | inl query =>
    simp only [ghost, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨inner, reached, rfl⟩ := supported
    obtain ⟨kept, grows⟩ := laws.step query before.1 prior.1 inner reached
    refine ⟨kept, fun flagged => ?_⟩
    obtain ⟨entry, member, returned, stop⟩ := prior.2 flagged
    exact ⟨entry, by rw [grows.2]; exact member, returned, stableStop_prefix σ _ _ entry.2.1 grows.1 stop⟩
  | inr request =>
    simp only [ghost, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨inner, reached, rfl⟩ := supported
    obtain ⟨_, ledger, _, _, observations⟩ :=
      read_support configuration created credential correct serverKid bounds mode request before.1 inner reached
    refine ⟨laws.read_step request before.1 prior.1 inner reached, fun flagged => ?_⟩
    dsimp only at flagged ⊢
    unfold Witnessed
    rw [observations, ledger]
    rcases Bool.or_eq_true_iff.mp flagged with old | fresh
    · obtain ⟨entry, member, returned, stop⟩ := prior.2 old
      exact ⟨entry, List.mem_append_left _ member, returned, stop⟩
    · simp only [triggered, Bool.and_eq_true] at fresh
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), fresh.2,
        stableStop_of_stopRequest σ _ _ request (laws.roster_inv before.1 prior.1).1 fresh.1⟩

/-- On the actual record run from a state satisfying the law invariant, the share event of `σ` has the same probability as the stopped share event (the share event without a stopped read) on the stopped run. -/
theorem share_stopped_run (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (laws : Laws (n := n) configuration created credential correct serverKid bounds mode)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (σ : Session budget) (winning : Bool)
    (publication : RegistrationNativeExperiment.Public) (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) Value)
    (start : State (n := n) configuration created credential) (initialized : laws.Inv start) :
    𝒟[(fun result => RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision (n := n) configuration budget filter guess σ winning
        created credential publication result) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct
        serverKid bounds mode) work).run start] {true} =
      𝒟[(fun result => RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision (n := n) configuration budget filter guess σ
          winning created credential publication (result.1, result.2.1) && !result.2.2) <$>
        (simulateQ (stopped (n := n) configuration created credential correct σ serverKid bounds mode) work).run (start, false)] {true} := by
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton, prEvent_map, prEvent_map]
  have erase : Prod.map id Prod.fst <$>
      (simulateQ (ghost (n := n) configuration created credential correct σ serverKid bounds mode) work).run (start, false) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct
        serverKid bounds mode) work).run start :=
    ghost_erase configuration created credential correct σ serverKid bounds mode work (start, false)
  rw [← erase, prEvent_map]
  have sound := OracleComp.simulateQ_run_preserves_inv_of_query (ghost (n := n) configuration created credential correct σ serverKid bounds mode)
    (fun state : State (n := n) configuration created credential × Bool =>
      laws.Inv state.1 ∧ (state.2 = true → Witnessed configuration created credential σ state.1))
    (fun query current prior => ghost_sound configuration created credential correct serverKid bounds mode laws σ query current prior)
    work (start, false) ⟨initialized, by simp⟩
  rw [prEvent_congr_of_support _ _ (fun result => RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision (n := n) configuration
      budget filter guess σ winning created credential publication (result.1, result.2.1) = true ∧ ¬result.2.2 = true) (fun result reached => ?_)]
  · rw [RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.program_good _ _
      (agreement configuration created credential correct σ serverKid bounds mode)
      (ghost_absorbing configuration created credential correct σ serverKid bounds mode)
      (stopped_absorbing configuration created credential correct σ serverKid bounds mode) work (start, false)
      (fun result => RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision (n := n) configuration budget filter guess σ winning
        created credential publication (result.1, result.2.1) = true)]
    refine prEvent_congr_of_support _ _ _ fun result _ => ?_
    rcases result with ⟨value, state, flag⟩
    cases flag <;> simp
  · obtain ⟨kept, flagged⟩ := sound result reached
    rcases result with ⟨value, state, flag⟩
    dsimp only [Prod.map_apply, id_eq] at kept flagged ⊢
    constructor
    · intro chosen
      refine ⟨chosen, fun up => ?_⟩
      have unflagged := share_unflagged configuration created credential filter guess σ winning publication value state
        (laws.roster_inv state kept) (flagged up)
      rw [chosen] at unflagged
      exact Bool.noConfusion unflagged
    · exact fun both => both.1

/-! ### Stopped profile and share -/

section Profile
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (Spec (source := source) (KemSK := KemSK) .P) Value)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)

/-- The initialized record profile in mode P with the stopped handler for `σ`: the decision is taken on the original outcome components and is false once a read was stopped. -/
noncomputable def stoppedProfile (σ : Session budget)
    (decision : (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) → (credential : RegistrationNativeMldsa.Credential source) →
      RegistrationNativeExperiment.Public → (Value × State (n := n) configuration created credential) → Bool) : StateT P ProbComp Bool :=
  fun previous => do
    let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng
    match returned : packet.val.1.ready with
    | none => pure (false, previous)
    | some ready =>
        (fun result => (decision ready.initial.created ready.initial.credential ready.initial.public (result.1, result.2.1) && !result.2.2,
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.physical configuration ready.initial.created
            ready.initial.credential result.2.1).backend.2.1.1)) <$>
          (simulateQ (stopped (n := n) configuration ready.initial.created ready.initial.credential correct σ ready.initial.public.serverKeyId
            bounds .P) (adversary ready.initial.public)).run
              (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
                identityIndex identifier rng previous packet ready returned, false)

/-- The stopped share of session coordinate `σ`: the share event of `σ` and no stopped read, on the stopped run. -/
noncomputable def stoppedShare (σ : Session budget) (winning : Bool) : ProbComp Bool :=
  Prod.fst <$> (stoppedProfile (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds adversary σ
    (RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision (n := n) configuration budget filter guess σ winning)).run previous

/-- Stop normalisation: given the per-query laws of the original record handler and their invariant at the initialized state, the share of `σ` and the stopped share of `σ` have the same probability. -/
theorem stopped_share_of_laws
    (laws : ∀ (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source) (serverKid : U64),
      Laws (n := n) configuration created credential correct serverKid bounds .P)
    (initialized : ∀ (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
        setup configuration.generator configuration.view previous identityIndex identifier rng)})
      (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (returned : packet.val.1.ready = some ready),
      (laws ready.initial.created ready.initial.credential ready.initial.public.serverKeyId).Inv
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd identityIndex
          identifier rng previous packet ready returned))
    (σ : Session budget) (winning : Bool) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareGame (n := n) configuration correct objects ensureInit serverEd identityIndex
        identifier rng bounds adversary budget filter guess previous σ winning] {true} =
      𝒟[stoppedShare (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds adversary filter guess
        previous σ winning] {true} := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareGame stoppedShare
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile stoppedProfile
  simp only [StateT.run, map_bind]
  refine bind_true _ _ _ fun packet _ => ?_
  rcases packet with ⟨⟨⟨constructor, choice⟩, world⟩, possible⟩
  cases choice with
  | none => rfl
  | some ready =>
    dsimp only
    simp only [Functor.map_map]
    exact share_stopped_run configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds .P
      (laws ready.initial.created ready.initial.credential ready.initial.public.serverKeyId) filter guess σ winning ready.initial.public
      (adversary ready.initial.public) _ (initialized _ ready rfl)

end Profile

end Record

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.RosterInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.RosterInv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.Grows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.Grows

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.Witnessed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.Witnessed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.Laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.Laws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.share_unflagged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.share_unflagged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.share_stopped_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.share_stopped_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.stoppedProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.stoppedProfile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.stoppedShare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.stoppedShare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.stopped_share_of_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStop.stopped_share_of_laws
