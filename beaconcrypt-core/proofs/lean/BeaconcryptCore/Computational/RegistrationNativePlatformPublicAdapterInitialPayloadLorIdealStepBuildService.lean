-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageClosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationResources
/-! The accepted Server service of a challenge Build in the ideal flattened family, for the initial-payload left-or-right proof.

Below the typed frontend, `LorIdealStepFrame.closure` runs the slot tracker over the actual masked backend and counter-free World closure, the one-key known-key reduction and the random-replay receive interpreter. `serverImpl` is this closure seen from the literal masked Server compiler (`StageServer.Spec`): the Server queries are routed by the literal frontend Server embedding and forwarded into the tracker interface. `build_source` shows that the typed frontend Build of the flattened family is exactly the literal masked Server Build program simulated by `serverImpl`.

The analysis of one accepted service with tracker marked active and empty is `service_step`. The service first issues the material demand, which the tracker records, and then runs the source stage chosen by the demand reply. The two challenge alternatives give the same accepted descriptor except for the application, so the observation `gate s`, which keeps the outcome only when the tracker recorded slot `s` and forgets receive plaintexts beyond their public view, has the same law. If the demand is refused, both alternatives are identical. If it returns known material or a hidden reference at another slot, the tracker records no slot or another slot and the remaining stage never changes the tracker (`LorTrackedService.Quiet`), so both observations are `none`. If it returns the hidden reference at slot `s`, which is the selected slot, the stage is the selected source stage, and its random-replay law with history forgotten beyond the public view is the same for the two equal-length applications (`IdealSelectedSource.application_equal`, reached through `IdealStageClosure.frontend`).

`prepare_tracker` shows that the preparation part of the Build (take, pin, lookup, preflight, occupancy, owned transcript hash, reservation) never changes the tracker: it issues no material service (`FrontendPreparationResources.prepare`), so it reaches the tracker only through stage effects. Every statement is an exact equality, an equality in distribution or a support fact on the actual source execution; no cryptographic assumption or execution premise is involved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxReceive (RawDecoder ReceiveSpec ReceiveState)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack
open RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService (Quiet quiet_run)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response : Type} {base : OracleSpec ι}

/-- The closure context below the typed frontend: closure state and tracker, known-key reduction state and receive history. -/
abbrev Context (n : Nat) (KemSK ProviderState : Type) :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
    (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)

/-- Keep an outcome only when the tracker recorded slot `s`, forgetting receive plaintexts beyond their public view. -/
def gate {Y : Type} (s : Slot n) (result : Y × Context n KemSK ProviderState) :
    Option (Y × ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
      (AdaptiveCtxDynamicKnownKeys.ReductionState × RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.State))) :=
  if result.2.1.2.selected = some s then
    some (result.1, (result.2.1, (result.2.2.1, RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project result.2.2.2)))
  else none

private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {T X Y : Type}
    (observe : X → Y) (work : StateT T M X) (before : T) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

section Closure
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (decode : RawDecoder)

/-- The closure below the typed frontend without the slot tracker. -/
noncomputable def untracked : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)
    (StateT (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState ×
      (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) ProbComp) :=
  stack (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate
    provider nonces) (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.reduction setup decode)

/-- A quiet frontend program leaves the tracker unchanged and otherwise runs the untracked closure. -/
theorem quiet_closure {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X)
    (quiet : Quiet work) (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (tracker : Tracker n) (rest : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.closure setup codec route wire sign seed scalar
      candidate provider nonces decode) (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward work)).run
        ((closeBefore, tracker), rest) =
      (fun result => (result.1, ((result.2.1, tracker), result.2.2))) <$>
        (simulateQ (untracked setup codec route wire sign seed scalar candidate provider nonces decode) work).run (closeBefore, rest) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.closure untracked
  rw [stack_run, stack_run, quiet_run quiet]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]

/-- The material demand is answered by the untracked closure and recorded by the tracker. -/
theorem demand_closure (message : RegistrationNativeRelatedFamily.Message)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (tracker : Tracker n) (rest : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.closure setup codec route wire sign seed scalar
      candidate provider nonces decode) (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend (n := n) (KemSK := KemSK) (.inr message)))).run
        ((closeBefore, tracker), rest) =
      (fun result => (result.1, ((result.2.1, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture result.1 tracker),
          result.2.2))) <$>
        ((untracked setup codec route wire sign seed scalar candidate provider nonces decode) (.inl (.inr message))).run
          (closeBefore, rest) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.closure untracked
  rw [stack_apply, stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler, StateT.run, simulateQ_map, map_apply,
    Functor.map_map, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.annotate]
  rfl

/-- The tracked closure seen from the literal masked Server compiler, through the literal frontend Server embedding. -/
noncomputable def serverImpl : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n)
    (StateT (Context n KemSK ProviderState) ProbComp) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.closure setup codec route wire sign seed scalar candidate provider
    nonces decode ∘ₛ (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward ∘ₛ
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server)

/-- Staged Server work under `serverImpl` keeps the tracker and runs the untracked closure on the frontend stage image. -/
theorem stage_closure {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (tracker : Tracker n) (rest : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    (simulateQ (serverImpl setup codec route wire sign seed scalar candidate provider nonces decode)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage work)).run ((closeBefore, tracker), rest) =
      (fun result => (result.1, ((result.2.1, tracker), result.2.2))) <$>
        (simulateQ (untracked setup codec route wire sign seed scalar candidate provider nonces decode)
          (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work)).run (closeBefore, rest) := by
  have staged : simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (n := n) (KemSK := KemSK))
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage work) =
      simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work := by
    rw [← QueryImpl.simulateQ_compose]
    congr 1
    funext query
    simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server]
  unfold serverImpl
  rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose,
    quiet_closure setup codec route wire sign seed scalar candidate provider nonces decode _
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorTrackedService.server_stage_quiet work), staged]

/-- The material demand of the masked Server compiler, under `serverImpl`, is answered by the untracked closure and recorded by the tracker. -/
theorem demand_server (message : RegistrationNativeRelatedFamily.Message)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (tracker : Tracker n) (rest : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    ((serverImpl setup codec route wire sign seed scalar candidate provider nonces decode) (.inl message)).run
        ((closeBefore, tracker), rest) =
      (fun result => (result.1, ((result.2.1, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture result.1 tracker),
          result.2.2))) <$>
        ((untracked setup codec route wire sign seed scalar candidate provider nonces decode) (.inl (.inr message))).run
          (closeBefore, rest) := by
  unfold serverImpl
  rw [QueryImpl.apply_compose, QueryImpl.apply_compose]
  exact demand_closure setup codec route wire sign seed scalar candidate provider nonces decode message closeBefore tracker rest

end Closure

/-- An outcome whose tracker did not record slot `s` is removed by the gate. -/
private theorem gate_carry {Y : Type} (s : Slot n) (tracker : Tracker n) (missed : tracker.selected ≠ some s)
    (work : ProbComp (Y × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState ×
      (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)))) :
    gate s <$> ((fun result => (result.1, ((result.2.1, tracker), result.2.2))) <$> work) =ᵈ
      (pure none : ProbComp (Option (Y × ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState ×
        Tracker n) × (AdaptiveCtxDynamicKnownKeys.ReductionState × RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.State))))) := by
  rw [Functor.map_map]
  simp only [gate, missed, ite_false]
  exact OracleComp.EvalDistEq.map_const work none

section Service
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (decode : RawDecoder)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)

/-- The selected source stage reached through the flattened closure, observed through the gate, is a fixed function of the public random law of `IdealSelectedSource`. -/
theorem selected_gate (s : Slot n) (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n)
    (chosen : reference.slot.val = selectedSlot) (before : RegistrationNativePlatformBoundCompiler.PublicState P × Bool)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (tracker : Tracker n) (known : AdaptiveCtxDynamicKnownKeys.ReductionState) (history : ReceiveState) :
    gate s <$> (simulateQ (serverImpl setup codec route wire sign seed scalar candidate provider nonces decode)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch setup.source view failure allocation erased helper sign
          writer selectedSlot knownKeys control initial placeholder (.hidden reference))).run before)).run
        ((closeBefore, tracker), (known, history)) =
      (fun outcome => if tracker.selected = some s then
          some ((match outcome.1.1.1.1 with
            | none => (.ok (.Err control), (outcome.1.1.1.2, true))
            | some actual => (actual, (outcome.1.1.1.2, before.2))),
            (((closeBefore.1, outcome.1.1.2), tracker), (outcome.1.2, outcome.2)))
        else none) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedSource.random setup.source allocation helper sign writer control
          reference placeholder decode initial before.1 closeBefore.2 known history := by
  have dispatchRun : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch setup.source view failure allocation erased
      helper sign writer selectedSlot knownKeys control initial placeholder (.hidden reference)).run before =
      (fun result => match result.1 with
        | none => (.ok (.Err control), (result.2, true))
        | some actual => (actual, (result.2, before.2))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected setup.source allocation helper sign writer control initial
          reference placeholder).run before.1 := by
    show _ <$> (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch setup.source view failure allocation erased
      helper sign writer selectedSlot knownKeys control initial placeholder (.hidden reference)).run before.1 = _
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_left chosen]
    rfl
  rw [show (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch setup.source view failure allocation erased helper sign
          writer selectedSlot knownKeys control initial placeholder (.hidden reference))).run before =
        simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage
          ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch setup.source view failure allocation erased helper sign
          writer selectedSlot knownKeys control initial placeholder (.hidden reference)).run before) from rfl,
    stage_closure, dispatchRun, simulateQ_map]
  unfold untracked
  rw [simulateQ_map, StateT.run_map, stack_run, RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageClosure.frontend]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.reduction
  rw [simulateQ_map, StateT.run_map, stack_run]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedSource.random
  simp only [Functor.map_map]
  rfl

/-- One accepted Server service with the tracker marked active and empty: the two equal-length challenge applications have the same gated law. -/
theorem service_step (s : Slot n) (chosen : selectedSlot = s.val) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (message : RegistrationNativeRelatedFamily.Message)
    (left right : Slice U8) (same : left.val.length = right.val.length)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P × Bool)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (tracker : Tracker n) (active : tracker.active = true) (empty : tracker.selected = none)
    (rest : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    gate s <$> (simulateQ (serverImpl setup codec route wire sign seed scalar candidate provider nonces decode)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target setup.source view failure allocation erased helper sign
        writer reserve selectedSlot knownKeys placeholder (.service control
          (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.initialApplication left initial) message)).run
        before)).run ((closeBefore, tracker), rest) =ᵈ
    gate s <$> (simulateQ (serverImpl setup codec route wire sign seed scalar candidate provider nonces decode)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target setup.source view failure allocation erased helper sign
        writer reserve selectedSlot knownKeys placeholder (.service control
          (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.initialApplication right initial) message)).run
        before)).run ((closeBefore, tracker), rest) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run_bind, StateT.run_lift, bind_assoc,
    pure_bind, simulateQ_bind, simulateQ_spec_query]
  rw [demand_server setup codec route wire sign seed scalar candidate provider nonces decode message closeBefore tracker rest,
    bind_map_left, bind_map_left, map_bind, map_bind]
  refine _root_.EvalDistEq.bind_right _ fun reply => ?_
  obtain ⟨choice, closeAfter, restAfter⟩ := reply
  cases choice with
  | none => exact _root_.EvalDistEq.refl _
  | some choice =>
    cases choice with
    | known output =>
      have kept : RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture (some (.known output)) tracker = tracker := by
        simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture, empty, active, ite_true]
      have missed : tracker.selected ≠ some s := by simp only [empty, ne_eq, reduceCtorEq, not_false_eq_true]
      dsimp only
      rw [kept]
      erw [stage_closure, stage_closure]
      exact (gate_carry s tracker missed _).trans (gate_carry s tracker missed _).symm
    | hidden reference =>
      by_cases hit : reference.slot = s
      · have selectedHit : reference.slot.val = selectedSlot := by rw [hit, chosen]
        dsimp only
        erw [selected_gate setup codec route wire sign seed scalar candidate provider nonces decode view failure allocation erased helper
            writer selectedSlot knownKeys placeholder s control _ reference selectedHit,
          selected_gate setup codec route wire sign seed scalar candidate provider nonces decode view failure allocation erased helper
            writer selectedSlot knownKeys placeholder s control _ reference selectedHit,
          RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedSource.application_equal setup.source allocation helper sign
            writer control reference placeholder decode _ right same]
        exact _root_.EvalDistEq.refl _
      · have missed : (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture (some (.hidden reference)) tracker).selected ≠
            some s := by
          rw [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture_hidden reference tracker active empty]
          exact fun h => hit (Option.some.inj h)
        dsimp only
        erw [stage_closure, stage_closure]
        exact (gate_carry s _ missed _).trans (gate_carry s _ missed _).symm

end Service

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.Context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.Context

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.gate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.untracked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.untracked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.quiet_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.quiet_closure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.demand_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.demand_closure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.serverImpl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.serverImpl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.stage_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.stage_closure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.demand_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.demand_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.selected_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.selected_gate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.service_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService.service_step
