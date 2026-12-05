-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageClosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame
/-! Lowering of the typed frontend Finish callback through the closure stack of the ideal initial-payload family.

The closure stack `LorIdealStepFrame.closure` (slot tracker over the masked backend and counter-free World, the one-key known-key reduction and the random-replay receive interpreter) answers the calls that a typed frontend program issues. `low work state` is the run of such a program under that stack, and `lowProject` is the closure part of `LorIdealStepFrame.project`: it keeps the closure state, the tracker and the reduction state exactly and forgets every application byte of the random receive history beyond its length and assigned-identifier prefix. `Observed observe work` says that the observed result and the projected closure state after `work` depend on the starting closure state only through `lowProject`.

Three kinds of fact are proved. Programs that call the closure only through masked-backend calls, World calls and accepted one-key CTX requests (coins, public hashes, selected seals) are observed exactly (`low_congruent`, from the Build layer facts `LorIdealStepBuildFrame.closure_build_layer`, `LorIdealStepFrame.reduction_layer` and `LorIdealStepFrame.receive_congruent`). Stage programs of the Beacon material controller run through the closure exactly as the full stage source evaluation `IdealStageEvaluation.source` over the World, reduction and receive states, with the masked backend and the tracker untouched (`stage_low`, from `IdealStageClosure.frontend` and `IdealStageEvaluation.source_pack`). The selected Beacon material stage, which opens the selected record by a raw request whose random-replay reply contains the stored application, is observed through `IdealBeaconInstall.observe`, which keeps the public reply bit, the application-erased owner and the environment (`selected_observed`, from `IdealBeaconClient.source_law`). Observation composes through binds (`observed_bind`): a continuation whose observed law depends on the earlier result only through its observation may follow an observed program.

From these, `finish_observed` shows that the whole masked Finish controller `StageFinish.finish` of an owner, embedded by `Frontend.finishEmbedding`, is observed through `IdealBeaconInstall.observe` from every owner view and environment, on every branch: a non-pending owner, an aborted pending authentication, failed or refused response preparation, a refused material demand, known material, hidden material of another slot and the selected slot. All statements are exact equalities of the actual source executions; nothing probabilistic or cryptographic is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxReceive (RawDecoder ReceiveSpec ReceiveState)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame (CloseBuild TrackBuild ServerBuild)
variable {n : Nat} {ι KemSK ProviderState Reader Response : Type} {base : OracleSpec ι}

/-- The closure state of the ideal family: closure and tracker over the reduction and receive states. -/
abbrev Context (n : Nat) (KemSK ProviderState : Type) :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
    (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)

/-- The projected closure state: the receive history keeps only public application views. -/
abbrev LowView (n : Nat) (KemSK ProviderState : Type) :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
    (AdaptiveCtxDynamicKnownKeys.ReductionState × RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.State)

/-- The closure part of the ideal state projection. -/
def lowProject : Context n KemSK ProviderState → LowView n KemSK ProviderState :=
  Prod.map id (Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project)

/-- Calls of the masked Finish controller: every preparation call and an accepted Server-compiler call. -/
def FinishSafe : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK).Domain → Prop
  | .inl _ => True
  | .inr query => ServerBuild query

section Closure
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (decode : RawDecoder)

local notation "CLOSURE" => RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.closure setup codec route wire sign seed
  scalar candidate provider nonces decode

/-- The run of a typed frontend program under the closure stack. -/
noncomputable def low {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X)
    (state : Context n KemSK ProviderState) : ProbComp (X × Context n KemSK ProviderState) :=
  (simulateQ CLOSURE (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward work)).run state

/-- The observed result and projected closure state of `work` depend on the closure state only through `lowProject`. -/
def Observed {X Y : Type} (observe : X → Y)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X) : Prop :=
  ∀ state state' : Context n KemSK ProviderState, lowProject state = lowProject state' →
    Prod.map observe lowProject <$> low setup codec route wire sign seed scalar candidate provider nonces decode work state =
      Prod.map observe lowProject <$> low setup codec route wire sign seed scalar candidate provider nonces decode work state'

/-- The closure stack is congruent for `lowProject` on every Build-kind tracker call. -/
theorem closure_congruent : Congruent CLOSURE (lowProject (n := n) (KemSK := KemSK) (ProviderState := ProviderState)) TrackBuild :=
  stack_congruent (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.closure_build_layer setup codec route wire sign
      seed scalar candidate provider nonces)
    (stack_congruent (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.reduction_layer setup.source.crypto)
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.receive_congruent decode))

/-- A program calling the closure only through Build-kind calls is observed exactly. -/
theorem low_congruent {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X)
    (safe : AllQueriesSatisfy work CloseBuild) :
    Observed setup codec route wire sign seed scalar candidate provider nonces decode id work := by
  intro state state' same
  exact program_congruent (closure_congruent setup codec route wire sign seed scalar candidate provider nonces decode) _
    (simulate_safe _ CloseBuild TrackBuild (fun query accepted =>
      (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK) (.inl query)
        TrackBuild).mpr accepted) work safe) state state' same

/-- Lowering commutes with mapping the program result. -/
theorem low_map {X Y : Type} (f : X → Y)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X) (state : Context n KemSK ProviderState) :
    low setup codec route wire sign seed scalar candidate provider nonces decode (f <$> work) state =
      Prod.map f id <$> low setup codec route wire sign seed scalar candidate provider nonces decode work state := by
  simp only [low, simulateQ_map, StateT.run_map]
  rfl

/-- Lowering commutes with sequencing. -/
theorem low_bind {X Y : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X)
    (next : X → OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) Y)
    (state : Context n KemSK ProviderState) :
    low setup codec route wire sign seed scalar candidate provider nonces decode (work >>= next) state =
      low setup codec route wire sign seed scalar candidate provider nonces decode work state >>= fun result =>
        low setup codec route wire sign seed scalar candidate provider nonces decode (next result.1) result.2 := by
  simp only [low, simulateQ_bind, StateT.run_bind]

/-- A pure program is observed. -/
theorem observed_pure {X Y : Type} (observe : X → Y) (value : X) :
    Observed (n := n) (KemSK := KemSK) setup codec route wire sign seed scalar candidate provider nonces decode observe (pure value) := by
  intro state state' same
  simp only [low, simulateQ_pure, StateT.run_pure, map_pure, Prod.map, same]

/-- A coarser observation of an observed program is observed. -/
theorem observed_weaken {X Y Z : Type} (observe : X → Y) (coarse : Y → Z)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X)
    (observed : Observed setup codec route wire sign seed scalar candidate provider nonces decode observe work) :
    Observed setup codec route wire sign seed scalar candidate provider nonces decode (coarse ∘ observe) work := by
  intro state state' same
  have mapped := congrArg (Functor.map (Prod.map coarse id)) (observed state state' same)
  simp only [Functor.map_map] at mapped
  exact mapped

/-- Observing a mapped program is observing the composite. -/
theorem observed_map {X Y Z : Type} (f : X → Y) (observe : Y → Z)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X)
    (observed : Observed setup codec route wire sign seed scalar candidate provider nonces decode (observe ∘ f) work) :
    Observed setup codec route wire sign seed scalar candidate provider nonces decode observe (f <$> work) := by
  intro state state' same
  have actual := observed state state' same
  simp only [low_map, Functor.map_map]
  exact actual

/-- An observed program followed by a continuation whose observed law depends on the earlier result only through its observation is observed. -/
theorem observed_bind {X Y Z W : Type} (observe : X → Y) (observeNext : Z → W)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X)
    (next : X → OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) Z)
    (first : Observed setup codec route wire sign seed scalar candidate provider nonces decode observe work)
    (rest : ∀ value value', observe value = observe value' → ∀ state state' : Context n KemSK ProviderState,
      lowProject state = lowProject state' →
      Prod.map observeNext lowProject <$> low setup codec route wire sign seed scalar candidate provider nonces decode (next value) state =
        Prod.map observeNext lowProject <$> low setup codec route wire sign seed scalar candidate provider nonces decode (next value') state') :
    Observed setup codec route wire sign seed scalar candidate provider nonces decode observeNext (work >>= next) := by
  classical
  intro state state' same
  let image : X × Context n KemSK ProviderState → Y × LowView n KemSK ProviderState := Prod.map observe lowProject
  let F : X × Context n KemSK ProviderState → ProbComp (W × LowView n KemSK ProviderState) := fun result =>
    Prod.map observeNext lowProject <$> low setup codec route wire sign seed scalar candidate provider nonces decode (next result.1) result.2
  let G : Y × LowView n KemSK ProviderState → ProbComp (W × LowView n KemSK ProviderState) := fun seen =>
    if found : ∃ result, image result = seen then F found.choose
    else Prod.map observeNext lowProject <$> low setup codec route wire sign seed scalar candidate provider nonces decode (work >>= next) state
  have factor : ∀ result, F result = G (image result) := by
    intro result
    have found : ∃ other, image other = image result := ⟨result, rfl⟩
    have pick : G (image result) = F found.choose := dite_eq_left found
    rw [pick]
    have parts := Prod.ext_iff.mp found.choose_spec
    exact (rest _ _ parts.1 _ _ parts.2).symm
  have expand : ∀ start : Context n KemSK ProviderState,
      Prod.map observeNext lowProject <$> low setup codec route wire sign seed scalar candidate provider nonces decode (work >>= next) start =
        (image <$> low setup codec route wire sign seed scalar candidate provider nonces decode work start) >>= G := by
    intro start
    rw [low_bind, map_bind, bind_map_left]
    exact bind_congr factor
  rw [expand, expand, first state state' same]

/-- An exactly observed program followed by observed continuations is observed. -/
theorem observed_then {X Z W : Type} (observeNext : Z → W)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X)
    (next : X → OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) Z)
    (first : Observed setup codec route wire sign seed scalar candidate provider nonces decode id work)
    (rest : ∀ value, Observed setup codec route wire sign seed scalar candidate provider nonces decode observeNext (next value)) :
    Observed setup codec route wire sign seed scalar candidate provider nonces decode observeNext (work >>= next) := by
  apply observed_bind setup codec route wire sign seed scalar candidate provider nonces decode id observeNext work next first
  intro value value' same state state' sameState
  have equal : value = value' := same
  subst equal
  exact rest value state state' sameState

end Closure

/-! ### Stage programs -/

/-- Frontend calls other than a material demand. -/
def Quiet : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain → Prop
  | .inl (.inr _) => False
  | _ => True

/-- The tracker leaves its state unchanged on a call other than a material demand. -/
private theorem track_query {S J : Type} {lowerSpec : OracleSpec.{0,0} J}
    (lower : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (StateT S (OracleComp lowerSpec)))
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain) (quiet : Quiet query)
    (state : S) (tracker : Tracker n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler lower (.inl query)).run (state, tracker) =
      (fun result => (result.1, (result.2, tracker))) <$> (lower query).run state := by
  have idle : ∀ answer, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.annotate query answer tracker = tracker := by
    rcases query with (backendQuery | demandQuery) | other
    · intro answer
      rfl
    · exact quiet.elim
    · intro answer
      rfl
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler, StateT.run, idle]

/-- A program without material demands runs through the tracker with the tracker unchanged. -/
theorem track_quiet {S J X : Type} {lowerSpec : OracleSpec.{0,0} J}
    (lower : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (StateT S (OracleComp lowerSpec)))
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X) (quiet : AllQueriesSatisfy work Quiet)
    (state : S) (tracker : Tracker n) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler lower)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward work)).run (state, tracker) =
      (fun result => (result.1, (result.2, tracker))) <$> (simulateQ lower work).run state := by
  induction work using OracleComp.inductionOn generalizing state with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    obtain ⟨admissible, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp quiet
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward]
    rw [track_query lower query admissible state tracker, bind_map_left, map_bind]
    exact bind_congr fun result => ih result.1 (later result.1) result.2

/-- Frontend stage programs issue no material demand. -/
theorem stage_quiet {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X) :
    AllQueriesSatisfy (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage (KemSK := KemSK)) work) Quiet := by
  apply simulate_safe _ (fun _ => True) Quiet _ work (true_safe _)
  rintro (effect | ctxQuery) -
  · exact simulate_safe _ (fun _ => True) Quiet (fun worldQuery _ =>
      (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)
        (.inr (.inl worldQuery)) Quiet).mpr trivial) _ (true_safe _)
  · exact (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)
      (.inr (.inr ctxQuery)) Quiet).mpr trivial

section Stage
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (decode : RawDecoder)

/-- A frontend stage program runs through the closure stack as the full stage source evaluation on the World, reduction and receive states; the masked backend and the tracker are unchanged. -/
theorem stage_low {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X)
    (closeState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (known : AdaptiveCtxDynamicKnownKeys.ReductionState) (history : ReceiveState) :
    low setup codec route wire sign seed scalar candidate provider nonces decode
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work) ((closeState, tracker), (known, history)) =
      (fun result => (result.1, (((closeState.1, result.2.1), tracker), result.2.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.source decode setup.source.crypto) work).run
          (closeState.2, (known, history)) := by
  unfold low RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.closure
  rw [stack_run, track_quiet _ _ (stage_quiet work),
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageClosure.frontend setup codec route wire sign seed scalar candidate provider
      nonces work closeState,
    ← RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.source_pack decode setup.source.crypto work closeState.2 known
      history]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.reduction
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, stack_run, AdaptiveCtxDynamicKnownKeys.wrapped]
  rfl

private theorem reshape {Y Z : Type} (observe : Y → Z)
    (outer : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.State n KemSK ProviderState) (tracker : Tracker n)
    (run : ProbComp (Y × RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.SourceState n)) :
    Prod.map observe (lowProject (KemSK := KemSK) (ProviderState := ProviderState)) <$>
        ((fun result => (result.1, (((outer, result.2.1), tracker), result.2.2))) <$> run) =
      (fun result => (result.1, (((outer, result.2.1), tracker), result.2.2))) <$>
        (Prod.map observe RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project <$> run) := by
  simp only [Functor.map_map]
  rfl

/-- The selected Beacon material stage, including the raw opening of the selected record, installation, refusal and abort, is observed through the public reply bit, the application-erased owner and the environment. -/
theorem selected_observed {Auxiliary : Type} {source : RegistrationNativeMldsa.Source} (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n) (env : EnvState Auxiliary) :
    Observed setup codec route wire sign seed scalar candidate provider nonces decode
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage (KemSK := KemSK))
        (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected owner ready reference).run current).run env)) := by
  rintro ⟨⟨closeState, tracker⟩, known, history⟩ ⟨⟨closeState', tracker'⟩, known', history'⟩ same
  simp only [lowProject, Prod.map, Prod.mk.injEq, id_eq] at same
  obtain ⟨⟨sameClose, sameTracker⟩, sameKnown, sameHistory⟩ := same
  subst sameClose sameTracker sameKnown
  have law := fun before => RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconClient.source_law decode setup.source.crypto
    owner current ready reference env before
  rw [stage_low, stage_low, reshape, reshape, law, law]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.project, sameHistory]

end Stage

/-! ### Query kinds of the Finish controller -/

private theorem environment_safe (query : (EnvEffects n).Domain) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment query)
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.Allowed := by
  rcases query with coin | capability
  · exact (allQueriesSatisfy_query_iff _ _).mpr trivial
  · cases capability <;> simp [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
      PqxdhServerAuthCtxAmbient.hash, RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.Allowed,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.Allowed]

/-- Every Beacon environment program issues only accepted stage calls. -/
theorem environment_program_safe {X : Type} (work : OracleComp (EnvEffects n) X) :
    AllQueriesSatisfy (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment work)
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.Allowed :=
  simulate_safe _ (fun _ => True) _ (fun query _ => environment_safe query) work (true_safe _)

/-- An accepted stage program of the Finish controller issues only accepted controller calls. -/
theorem stage_finish_safe {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X)
    (allowed : AllQueriesSatisfy work RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.Allowed) :
    AllQueriesSatisfy (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage (KemSK := KemSK)) work) FinishSafe :=
  simulate_safe _ _ FinishSafe (fun query accepted =>
    (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK)
      (.inr (.inr query)) FinishSafe).mpr accepted) work allowed

/-- An accepted stage program reaches the closure only through Build-kind calls. -/
theorem stage_safe {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X)
    (allowed : AllQueriesSatisfy work RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.Allowed) :
    AllQueriesSatisfy (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage (KemSK := KemSK)) work) CloseBuild :=
  simulate_safe _ _ CloseBuild (fun query accepted =>
    RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.server_safe (KemSK := KemSK) (.inr query) accepted) work allowed

/-- Every original frontend call is a masked-backend call. -/
theorem original_safe (query : (RegistrationNativePublicFrontend.Spec n KemSK).Domain) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.original query) CloseBuild := by
  rcases query with (message | ((demandMessage | common) | kem)) | other
  · exact (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) _ CloseBuild).mpr
      trivial
  · exact allQueriesSatisfy_pure _ _
  · exact (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) _ CloseBuild).mpr
      trivial
  · exact (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) _ CloseBuild).mpr
      trivial
  · exact (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) _ CloseBuild).mpr
      trivial

/-- Every embedded preparation call reaches only masked-backend calls. -/
theorem prefix_safe (setup : Setup base KemSK) (scalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.PrefixSpec n KemSK).Domain) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix setup scalar query) CloseBuild := by
  rcases query with ⟨message | ((demandMessage | common) | kem), excluded⟩
  · cases scalar with
    | none => exact original_safe (.inl (.inl message))
    | some scalar =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
      split
      · exact allQueriesSatisfy_pure _ _
      · exact original_safe _
  · exact (excluded trivial).elim
  · exact original_safe (.inl (.inr (.inl (.inr common))))
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
    exact simulate_safe _ (fun _ => True) CloseBuild (fun routed _ => original_safe (.inl (.inr (.inr routed)))) _ (true_safe _)

/-- Every accepted call of the masked Finish controller reaches the closure only through Build-kind calls. -/
theorem embedding_safe (setup : Setup base KemSK) (scalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK).Domain) (accepted : FinishSafe query) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup scalar query) CloseBuild := by
  rcases query with prefixQuery | serverQuery
  · exact prefix_safe setup scalar prefixQuery
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.server_safe (KemSK := KemSK) serverQuery accepted

/-- The embedding of the controller's stage calls is the frontend stage compiler. -/
theorem embed_stage {X : Type} (setup : Setup base KemSK) (scalar : Option PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup scalar)
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage (KemSK := KemSK)) work) =
      simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage]
    exact bind_congr fun answer => ih answer

/-- The controller's abort continuation issues only accepted stage calls. -/
theorem abort_safe {Auxiliary X : Type} {source : RegistrationNativeMldsa.Source} (owner current : SelectedOwner source)
    (env : EnvState Auxiliary) (value : X) :
    AllQueriesSatisfy ((((RegistrationNativePlatformBeaconMaterialFrontend.abort
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (KemSK := KemSK)) owner *>
        (pure value : RegistrationNativePlatformBeaconMaterialFrontend.M source Auxiliary
          (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK)) X)).run current).run env)) FinishSafe := by
  simp only [RegistrationNativePlatformBeaconMaterialFrontend.abort, seqRight_eq_bind, bind_assoc, StateT.run_bind, StateT.run_lift,
    StateT.run_pure, pure_bind]
  exact allQueriesSatisfy_bind (stage_finish_safe _ (environment_safe _)) fun _ => allQueriesSatisfy_pure _ _

/-! ### The masked Finish controller and the typed frontend Finish -/

/-- The observation of a typed frontend Finish: the reply bit under the Rust result and the application-erased frontend. -/
def finishObserve {source : RegistrationNativeMldsa.Source} {P : Type}
    (result : RustM (Option Pqxdh.Bytes) × RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    RustM Bool × RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.reply result.1,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject result.2)

private theorem selected_idem {source : RegistrationNativeMldsa.Source} (owner : SelectedOwner source) :
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected
        (RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected owner) =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected owner := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.phase_idem]

/-- Forgetting stored completed applications twice is forgetting them once. -/
theorem initialProject_idem {source : RegistrationNativeMldsa.Source} {P : Type}
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject
        (RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject front) =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject front := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.project_idem]

section Controller
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (decode : RawDecoder) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)

local notation "OBS" => Observed setup codec route wire sign seed scalar candidate provider nonces decode

/-- Pointwise equal observations observe the same programs. -/
theorem observed_congr {X Y : Type} (observe observe' : X → Y) (equal : ∀ value, observe value = observe' value)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X) (observed : OBS observe work) :
    OBS observe' work := by
  have same : observe = observe' := funext equal
  subst same
  exact observed

/-- A program calling the closure only through Build-kind calls is observed through every observation. -/
theorem observed_of_safe {X Y : Type} (observe : X → Y)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X) (safe : AllQueriesSatisfy work CloseBuild) :
    OBS observe work :=
  observed_weaken setup codec route wire sign seed scalar candidate provider nonces decode id observe work
    (low_congruent setup codec route wire sign seed scalar candidate provider nonces decode work safe)

/-- An accepted program of the Finish controller is observed through every observation. -/
theorem embedded_observed (ownerScalar : Option PqxdhJointGapDh.ScalarBytes) {X Y : Type} (observe : X → Y)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK) X) (safe : AllQueriesSatisfy work FinishSafe) :
    OBS observe (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar) work) :=
  observed_of_safe setup codec route wire sign seed scalar candidate provider nonces decode observe _
    (simulate_safe _ FinishSafe CloseBuild (embedding_safe setup ownerScalar) work safe)

/-- The controller's preparation issues only preparation calls. -/
theorem prepared_safe {Auxiliary : Type} {source : RegistrationNativeMldsa.Source} (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState Auxiliary) :
    AllQueriesSatisfy (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prepared (n := n) (KemSK := KemSK) setup source
      packet).run owner).run env) FinishSafe :=
  simulate_safe _ (fun _ => True) FinishSafe (fun query _ =>
    (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK) (.inl query)
      FinishSafe).mpr trivial) _ (true_safe _)

/-- Every material branch of the Beacon controller is observed: known material and other-slot hidden material exactly, the selected slot through the public installation observer. -/
theorem branch_observed (ownerScalar : Option PqxdhJointGapDh.ScalarBytes) {Auxiliary : Type} {source : RegistrationNativeMldsa.Source}
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) (env : EnvState Auxiliary) :
    OBS RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar)
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage (KemSK := KemSK))
          (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch setup.source wire.frameWrite selectedSlot knownKeys
            owner ready choice).run current).run env))) := by
  rw [embed_stage]
  cases choice with
  | known output =>
    apply observed_of_safe setup codec route wire sign seed scalar candidate provider nonces decode
    apply stage_safe
    exact environment_program_safe (((RegistrationNativePlatformBeaconMaterialFrontend.program setup.source wire.frameWrite owner ready
      (.known output)).run current).run env)
  | hidden reference =>
    by_cases chosen : reference.slot.val = selectedSlot
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, chosen, ite_true]
      exact selected_observed setup codec route wire sign seed scalar candidate provider nonces decode owner current ready reference env
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, chosen, ite_false]
      apply observed_of_safe setup codec route wire sign seed scalar candidate provider nonces decode
      apply stage_safe
      exact environment_program_safe (((RegistrationNativePlatformBeaconMaterialFrontend.program setup.source wire.frameWrite owner ready
        (.hidden ⟨reference.slot, (knownKeys reference.slot.val, reference.nonce)⟩)).run current).run env)

/-- The material completion (demand, refusal abort and every material branch) is observed through the public installation observer. -/
theorem complete_observed (ownerScalar : Option PqxdhJointGapDh.ScalarBytes) {Auxiliary : Type} {source : RegistrationNativeMldsa.Source}
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready) (env : EnvState Auxiliary) :
    OBS RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar)
        (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete setup.source wire.frameWrite selectedSlot knownKeys
          owner ready).run current).run env)) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete, StateT.run_bind, StateT.run_lift, bind_assoc,
    pure_bind, simulateQ_bind]
  apply observed_then
  · exact embedded_observed setup codec route wire sign seed scalar candidate provider nonces decode ownerScalar id _
      ((allQueriesSatisfy_query_iff _ _).mpr trivial)
  · intro choice
    cases choice with
    | none =>
      dsimp only
      exact embedded_observed setup codec route wire sign seed scalar candidate provider nonces decode ownerScalar _ _
        (abort_safe owner current env _)
    | some choice =>
      dsimp only
      exact branch_observed setup codec route wire sign seed scalar candidate provider nonces decode selectedSlot knownKeys
        ownerScalar owner current ready choice env

/-- The controller after preparation is observed on every preparation result, including failures and refusals. -/
theorem after_observed (ownerScalar : Option PqxdhJointGapDh.ScalarBytes) {Auxiliary : Type} {source : RegistrationNativeMldsa.Source}
    (owner current : SelectedOwner source) (result : RustM (Option RegistrationBeaconReferenceRoot.Ready)) (env : EnvState Auxiliary) :
    OBS RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar)
        (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after setup.source wire.frameWrite selectedSlot knownKeys
          owner result).run current).run env)) := by
  cases result with
  | ok value =>
    cases value with
    | none =>
      exact embedded_observed setup codec route wire sign seed scalar candidate provider nonces decode ownerScalar _ _
        (abort_safe owner current env _)
    | some ready =>
      exact complete_observed setup codec route wire sign seed scalar candidate provider nonces decode selectedSlot knownKeys
        ownerScalar owner current ready env
  | fail error =>
    exact embedded_observed setup codec route wire sign seed scalar candidate provider nonces decode ownerScalar _ _
      (abort_safe owner current env _)
  | div =>
    exact embedded_observed setup codec route wire sign seed scalar candidate provider nonces decode ownerScalar _ _
      (abort_safe owner current env _)

/-- The whole masked Finish controller of an owner is observed through the public installation observer, from every owner view and environment, on every branch. -/
theorem finish_observed (ownerScalar : Option PqxdhJointGapDh.ScalarBytes) {Auxiliary : Type} {source : RegistrationNativeMldsa.Source}
    (packet : Option registration.ResponsePacket) (view : SelectedOwner source) (env : EnvState Auxiliary) :
    OBS RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar)
        (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish setup wire selectedSlot knownKeys source packet).run
          view).run env)) := by
  rcases view with ⟨pin, identity, prekey, kemHandle, kemPublic, worldOwner, phase, history⟩
  cases phase with
  | initSent pending oneTime =>
    cases moved : pending.aborted_state with
    | ok aborted =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish, StateT.run_bind, StateT.run_get, pure_bind, moved,
        simulateQ_bind]
      apply observed_then
      · exact embedded_observed setup codec route wire sign seed scalar candidate provider nonces decode ownerScalar id _
          (prepared_safe setup _ _ _)
      · intro prepared
        rcases prepared with ⟨⟨result, current⟩, afterEnv⟩
        cases result with
        | fail error =>
          exact after_observed setup codec route wire sign seed scalar candidate provider nonces decode selectedSlot knownKeys ownerScalar _
            current (.fail error) afterEnv
        | div =>
          exact after_observed setup codec route wire sign seed scalar candidate provider nonces decode selectedSlot knownKeys ownerScalar _
            current .div afterEnv
        | ok outcome => cases outcome with
          | rejected =>
            simp only [RegistrationBeaconReferenceCompiler.Preparation.after, StateT.run_pure, simulateQ_pure]
            exact observed_pure setup codec route wire sign seed scalar candidate provider nonces decode _ _
          | finished ready =>
            exact after_observed setup codec route wire sign seed scalar candidate provider nonces decode selectedSlot knownKeys ownerScalar _
              current (.ok ready) afterEnv
    | fail error =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish, StateT.run_bind, StateT.run_get, pure_bind, moved,
        StateT.run_pure, simulateQ_pure]
      exact observed_pure setup codec route wire sign seed scalar candidate provider nonces decode _ _
    | div =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish, StateT.run_bind, StateT.run_get, pure_bind, moved,
        StateT.run_pure, simulateQ_pure]
      exact observed_pure setup codec route wire sign seed scalar candidate provider nonces decode _ _
  | fresh | freshWithCoins _ | aborted _ | established _ =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish, StateT.run_bind, StateT.run_get, pure_bind,
      StateT.run_pure, simulateQ_pure]
    exact observed_pure setup codec route wire sign seed scalar candidate provider nonces decode _ _

/-- The typed frontend Finish from a fixed frontend state is observed through the reply bit and the application-erased frontend, for every owner index (present or absent) and every response. -/
theorem frontend_observed {source : RegistrationNativeMldsa.Source} {P : Type} (index : Nat) (packet : Option registration.ResponsePacket)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    OBS finishObserve ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish (n := n) (KemSK := KemSK) setup wire source
      selectedSlot knownKeys index packet).run front) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish
  simp only [StateT.run]
  split
  · exact observed_pure setup codec route wire sign seed scalar candidate provider nonces decode _ _
  · rename_i owner found
    apply observed_map
    refine observed_congr setup codec route wire sign seed scalar candidate provider nonces decode _ _ ?_ _
      (observed_weaken setup codec route wire sign seed scalar candidate provider nonces decode _
        (fun seen => (seen.1.1, RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject
          (({ front.1.1 with beacons := front.1.1.beacons.set index { owner with view := seen.1.2 }, environment := seen.2 }, front.1.2),
            front.2))) _
        (finish_observed setup codec route wire sign seed scalar candidate provider nonces decode selectedSlot knownKeys owner.scalar packet
          owner.view front.1.1.environment))
    intro result
    simp only [Function.comp, finishObserve, RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.observe,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.project,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.frontend, List.map_set,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.owner, selected_idem]

/-- The typed frontend Finish under the closure stack: from two frontend states with the same application-erased image and two closure states with the same projection, the reply bit, the application-erased frontend and the projected closure state have the same law. -/
theorem frontend_finish_low {source : RegistrationNativeMldsa.Source} {P : Type} (index : Nat) (packet : Option registration.ResponsePacket)
    (front front' : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (sameFront : RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject front =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject front')
    (state state' : Context n KemSK ProviderState) (sameState : lowProject state = lowProject state') :
    Prod.map finishObserve lowProject <$> low setup codec route wire sign seed scalar candidate provider nonces decode
        ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish setup wire source selectedSlot knownKeys index packet).run
          front) state =
      Prod.map finishObserve lowProject <$> low setup codec route wire sign seed scalar candidate provider nonces decode
        ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish setup wire source selectedSlot knownKeys index packet).run
          front') state' := by
  have absorb : (fun result => Prod.map finishObserve (lowProject (n := n) (KemSK := KemSK) (ProviderState := ProviderState))
      (Prod.map (Prod.map id (RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject (source := source) (P := P)))
        id result)) = Prod.map finishObserve lowProject := by
    funext result
    simp only [Prod.map, id_eq, finishObserve, initialProject_idem]
  have reduce : ∀ (start : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
      (closure : Context n KemSK ProviderState),
      Prod.map finishObserve lowProject <$> low setup codec route wire sign seed scalar candidate provider nonces decode
          ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish setup wire source selectedSlot knownKeys index packet).run
            start) closure =
        Prod.map finishObserve lowProject <$> low setup codec route wire sign seed scalar candidate provider nonces decode
          ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish setup wire source selectedSlot knownKeys index packet).run
            (RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject start)) closure := by
    intro start closure
    have frame : Prod.map finishObserve lowProject <$> low setup codec route wire sign seed scalar candidate provider nonces decode
          (Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject <$>
            (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish (n := n) (KemSK := KemSK) setup wire source selectedSlot
              knownKeys index packet).run start) closure =
        Prod.map finishObserve lowProject <$> low setup codec route wire sign seed scalar candidate provider nonces decode
          (Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject <$>
            (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish setup wire source selectedSlot knownKeys index packet).run
              (RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject start)) closure := by
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendFrame.finish_source]
    rw [low_map, low_map, Functor.map_map, Functor.map_map, absorb] at frame
    exact frame
  rw [reduce front state, reduce front' state', sameFront]
  exact frontend_observed setup codec route wire sign seed scalar candidate provider nonces decode selectedSlot knownKeys index packet
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject front') state state' sameState

end Controller

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.Context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.Context

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.LowView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.LowView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.lowProject' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.lowProject

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.FinishSafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.FinishSafe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.low

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.Observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.Observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.closure_congruent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.closure_congruent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.low_congruent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.low_congruent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.low_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.low_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.low_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.low_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.observed_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.observed_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.observed_weaken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.observed_weaken

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.observed_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.observed_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.observed_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.observed_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.observed_then' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.observed_then

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.Quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.Quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.track_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.track_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.stage_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.stage_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.stage_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.stage_low

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.selected_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.selected_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.environment_program_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.environment_program_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.stage_finish_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.stage_finish_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.stage_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.stage_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.original_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.original_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.prefix_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.prefix_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.embedding_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.embedding_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.embed_stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.embed_stage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.abort_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.abort_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.finishObserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.finishObserve

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.initialProject_idem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.initialProject_idem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.observed_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.observed_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.observed_of_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.observed_of_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.embedded_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.embedded_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.prepared_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.prepared_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.branch_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.branch_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.complete_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.complete_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.after_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.after_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.finish_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.finish_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.frontend_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.frontend_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.frontend_finish_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.frontend_finish_low
