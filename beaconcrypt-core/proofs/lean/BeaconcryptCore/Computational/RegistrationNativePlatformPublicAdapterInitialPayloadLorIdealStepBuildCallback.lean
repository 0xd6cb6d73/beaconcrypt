-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService
/-! The typed frontend Build callback of a challenge in the ideal flattened family, for the initial-payload left-or-right proof.

`build_source` writes the typed Build of `LorIdealStepFrame.frontend` as the literal masked Server Build program (`StageServer.native`) simulated by `LorIdealStepBuildService.serverImpl`. The preparation part of that program (take, pin, lookup, preflight, occupancy, owned transcript hash, reservation) issues no material service (`FrontendPreparationResources.prepare`), so under the flattened closure it reaches the tracker only through quiet stage effects and never changes it (`prepare_tracker`).

`callback_step` is the challenge comparison at the typed frontend: with the tracker marked active and empty and the selected slot equal to `s`, the typed Build with application `left` and the one with an equal-length application `right` have the same law under `observe s`, which keeps an outcome only when the tracker recorded slot `s` and forgets completed Beacon applications and receive plaintexts beyond their public view. By `LorIdealStepBuildPrepare.program_application` both runs are the common preparation for `left` followed by the literal resumption with the accepted application replaced; a finished preparation resumes identically, and an accepted descriptor resumes with one service, compared by `LorIdealStepBuildService.service_step`. The comparison is over the actual source execution; no cryptographic assumption or execution premise is involved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxReceive (RawDecoder ReceiveSpec ReceiveState)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService (Context gate serverImpl untracked)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response : Type} {base : OracleSpec ι}

/-- Queries of the masked Server compiler that are stage effects (not a material demand). -/
def StageQuery : (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).Domain → Prop
  | .inl _ => False
  | .inr _ => True

section Prepare
variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)

/-- Every non-service leaf of the literal masked Server compiler issues only stage effects. -/
theorem target_stage (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (excluded : ¬ RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.serviceQuery query)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P × Bool) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n) source view failure allocation
      erased helper sign writer reserve selectedSlot knownKeys placeholder query).run before) StageQuery := by
  have staged : ∀ {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X),
      AllQueriesSatisfy (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage work) StageQuery := fun work =>
    simulate_safe _ (fun _ => True) StageQuery (fun query _ =>
      (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) (.inr query)
        StageQuery).mpr trivial) _ (true_safe _)
  cases query with
  | adHash pending => exact staged _
  | pin current => exact staged _
  | reserve => exact staged _
  | present keyId =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run_lift]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) fun _ => trivial
  | service control initial message => exact (excluded trivial).elim

/-- The literal preparation, interpreted by the masked Server compiler, issues only stage effects. -/
theorem prepare_stage (handle : Nat) (application : Option (Slice U8)) (server : RegistrationServerMaterialFrontend.State)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P × Bool) :
    AllQueriesSatisfy ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n) source view failure
      allocation erased helper sign writer reserve selectedSlot knownKeys placeholder)
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare handle application server)).run before)
      StageQuery := by
  have free : AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare handle application server)
      (fun query => ¬ RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.serviceQuery query) :=
    (isQueryBoundP_zero_iff _ _).mp (by
      simpa only [not_not] using
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources.prepare handle application server)
  exact simulate_run_safe _ _ StageQuery
    (fun query excluded state => target_stage source view failure allocation erased helper sign writer reserve selectedSlot knownKeys
      placeholder query excluded state) _ free before

end Prepare

section Tracker
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (decode : RawDecoder)

/-- Stage effects under `serverImpl` keep the tracker. -/
theorem server_preserves (tracker : Tracker n) :
    Preserves (serverImpl setup codec route wire sign seed scalar candidate provider nonces decode)
      (fun context => context.1.2 = tracker) StageQuery := by
  rintro (message | query) admissible ⟨⟨closeBefore, current⟩, rest⟩ kept result member
  · exact admissible.elim
  · have run : ((serverImpl setup codec route wire sign seed scalar candidate provider nonces decode) (.inr query)).run
        ((closeBefore, current), rest) =
        (fun result => (result.1, ((result.2.1, current), result.2.2))) <$>
          (simulateQ (untracked setup codec route wire sign seed scalar candidate provider nonces decode)
            (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage query)).run (closeBefore, rest) := by
      unfold serverImpl
      rw [QueryImpl.apply_compose, QueryImpl.apply_compose]
      exact RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.quiet_closure setup codec route wire sign seed
        scalar candidate provider nonces decode _ (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.stage_quiet query)
        closeBefore current rest
    rw [run, support_map] at member
    obtain ⟨inner, -, rfl⟩ := member
    exact kept

end Tracker

/-- Keep an outcome of the typed frontend only when the tracker recorded slot `s`, forgetting completed Beacon applications and receive plaintexts beyond their public view. -/
def observe {X : Type} {source : RegistrationNativeMldsa.Source} (s : Slot n)
    (result : X × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P × Context n KemSK ProviderState)) :
    Option (X × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
        (AdaptiveCtxDynamicKnownKeys.ReductionState × RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.State)))) :=
  if result.2.2.1.2.selected = some s then
    some (result.1, (RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject result.2.1,
      (result.2.2.1, (result.2.2.2.1, RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project result.2.2.2.2))))
  else none

/-- An observation of a typed outcome built from a service outcome without changing its closure context is a function of the gated service outcome, so it inherits equality in distribution. -/
theorem observe_step {X Y : Type} {source : RegistrationNativeMldsa.Source} (s : Slot n)
    (build : Y × Context n KemSK ProviderState →
      X × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P × Context n KemSK ProviderState))
    (context : ∀ result, (build result).2.2 = result.2)
    (value : ∀ result other, result.1 = other.1 → (build result).1 = (build other).1 ∧ (build result).2.1 = (build other).2.1)
    (work other : ProbComp (Y × Context n KemSK ProviderState)) (same : gate s <$> work =ᵈ gate s <$> other) :
    (fun result => observe s (build result)) <$> work =ᵈ (fun result => observe s (build result)) <$> other := by
  let rebuild : Y × ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
      (AdaptiveCtxDynamicKnownKeys.ReductionState × RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.State)) →
      Y × Context n KemSK ProviderState := fun gated => (gated.1, (gated.2.1, (gated.2.2.1, AdaptiveCtxReceive.initialState)))
  have factor : (fun result => observe s (build result)) = (fun gated => gated.map fun kept =>
      ((build (rebuild kept)).1, (RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject (build (rebuild kept)).2.1,
        kept.2))) ∘ gate s := by
    funext result
    obtain ⟨outcome, ⟨closeAfter, trackerAfter⟩, known, history⟩ := result
    obtain ⟨sameValue, sameFront⟩ := value (outcome, ((closeAfter, trackerAfter), (known, history)))
      (rebuild (outcome, ((closeAfter, trackerAfter), (known, RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project history))))
      rfl
    have kept := context (outcome, ((closeAfter, trackerAfter), (known, history)))
    simp only [Function.comp_apply, observe, gate, kept]
    split
    · simp only [Option.map_some, sameValue, sameFront]
    · rfl
  rw [factor, comp_map, comp_map]
  exact same.map _

section Callback
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial) (decode : RawDecoder)

/-- The typed frontend Build of the flattened family is the literal masked Server Build program under `serverImpl`. -/
theorem build_source (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) (context : Context n KemSK ProviderState) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.frontend setup checks codec route wire source sign seed scalar
      candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased
      helper writer selectedSlot knownKeys placeholder decode (.inl (.inr (.build handle application)))).run (front, context) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (serverImpl setup codec route wire sign seed scalar candidate provider nonces decode)
          ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native setup.source view failure allocation erased helper sign
            writer reservePeer selectedSlot knownKeys placeholder handle application).run front)).run context := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.frontend serverImpl
  rw [stack_apply, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose]
  rfl

/-- The challenge comparison at the typed frontend: with the tracker marked active and empty and the selected slot equal to `s`, equal-length applications give the same observed law. -/
theorem callback_step (s : Slot n) (chosen : selectedSlot = s.val) (handle : Nat) (left right : Slice U8)
    (same : left.val.length = right.val.length)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (tracker : Tracker n) (active : tracker.active = true) (empty : tracker.selected = none)
    (rest : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    observe s <$> (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.frontend setup checks codec route wire source sign
      seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer selectedSlot knownKeys placeholder decode (.inl (.inr (.build handle (some left))))).run
        (front, ((closeBefore, tracker), rest)) =ᵈ
    observe s <$> (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.frontend setup checks codec route wire source sign
      seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer selectedSlot knownKeys placeholder decode (.inl (.inr (.build handle (some right))))).run
        (front, ((closeBefore, tracker), rest)) := by
  have hash := RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.target_hash (n := n) setup.source view failure
    allocation erased helper sign writer reservePeer selectedSlot knownKeys placeholder
  have nativeRun : ∀ application : Option (Slice U8),
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native (n := n) setup.source view failure allocation erased helper sign
        writer reservePeer selectedSlot knownKeys placeholder handle application).run front =
      _ <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target setup.source view failure allocation erased helper
          sign writer reservePeer selectedSlot knownKeys placeholder)
          ((RegistrationNativePlatformServerFrontendProgram.program handle application).run front.1.1.server)).run
          ((front.1.1.environment.receipts, front.1.2), front.2) := fun _ => rfl
  rw [build_source, build_source, nativeRun, nativeRun,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.program_application _ hash handle left left rfl,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.program_application _ hash handle left right same]
  simp only [StateT.run_bind, simulateQ_map, simulateQ_bind, StateT.run_map, Functor.map_map, map_bind]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun outcome member => ?_
  obtain ⟨⟨prepared, serverAfter⟩, ⟨closeAfter, trackerAfter⟩, restAfter⟩ := outcome
  have kept : trackerAfter = tracker :=
    program_preserves (server_preserves setup codec route wire sign seed scalar candidate provider nonces decode tracker) _
      (prepare_stage setup.source view failure allocation erased helper sign writer reservePeer selectedSlot knownKeys placeholder handle
        (some left) front.1.1.server ((front.1.1.environment.receipts, front.1.2), front.2)) ((closeBefore, tracker), rest) rfl _ member
  subst kept
  cases prepared with
  | finished reply state => exact _root_.EvalDistEq.refl _
  | demand control initial message state =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality.application,
      RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.resume_demand, StateT.run_map, simulateQ_map,
      Functor.map_map]
    refine observe_step s _ (fun _ => rfl) ?_ _ _
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.service_step setup codec route wire sign seed scalar
        candidate provider nonces decode view failure allocation erased helper writer reservePeer selectedSlot knownKeys placeholder s chosen
        control initial message left right same serverAfter closeAfter trackerAfter active empty restAfter)
    rintro ⟨outcome, context⟩ ⟨other, otherContext⟩ equal
    simp only at equal
    subst equal
    exact ⟨rfl, rfl⟩

end Callback

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.StageQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.StageQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.target_stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.target_stage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.prepare_stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.prepare_stage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.server_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.server_preserves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.observe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.observe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.observe_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.observe_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.build_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.callback_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildCallback.callback_step
