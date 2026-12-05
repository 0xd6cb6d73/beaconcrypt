-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
/-! The observed current Beacon factor keeps the original collector state separate from its local environment/Stage state. Successful reached root continuations therefore supply their original pre-clear request and collector occurrence without changing the receipt's backend type. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut
open BeaconcryptCore.Refinement
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E Auxiliary A B Log S : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev RootSpec := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Trace := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace S
local notation "Factor" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.M (mlSource := source) (E := E) n KemSK Auxiliary Log
abbrev Local := EnvState Auxiliary × List Log
abbrev Whole := Local (Auxiliary := Auxiliary) (Log := Log) × (S × Trace (S := S))

noncomputable def evaluate (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : Factor A) : StateT (Whole (Auxiliary := Auxiliary) (Log := Log) (S := S)) ProbComp A := fun before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation) (work.run before.1)).run before.2

private theorem evaluate_pure (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (value : A) : evaluate implementation (pure value : Factor A) = pure value := by
  funext before
  simp only [evaluate, StateT.run_pure, simulateQ_pure, map_pure]
  rfl

private theorem evaluate_bind (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : Factor A) (next : A → Factor B) :
    evaluate implementation (work >>= next) = (evaluate implementation work >>= fun value => evaluate implementation (next value)) := by
  funext before
  simp only [evaluate, StateT.run, StateT.monad_bind_def, StateT.bind, simulateQ_bind, map_bind, bind_map_left]

/-- Env-only agreement support gives the same actual nested source root receipt in the original collector backend, with no additional native query or assumed root correspondence. -/
theorem agreement (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (environment nextEnvironment : EnvState Auxiliary) (before after : S × Trace (S := S)) (completed : agreement.BeaconAgreement)
    (supported : ((.ok (.BeaconComplete completed), nextEnvironment), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement
          (n := n) (E := E) setup owner oneTime) (RegistrationAgreementExecutor.beacon authenticated)).run environment)).run before)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.Witness implementation completed after.2 := by
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.nested setup implementation owner oneTime authenticated
    [] [] environment nextEnvironment before after completed
  have handlers := funext (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement_lift
    (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime)
  rw [handlers, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.simulate_lift,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.lift_run,
    simulateQ_map, StateT.run_map, support_map]
  exact ⟨((.ok (.BeaconComplete completed), nextEnvironment), after), supported, rfl⟩

private theorem map_apply {X Y T : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT T m X) (before : T) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem lift_support
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.Lower
      (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) A)
    (before after : Whole (Auxiliary := Auxiliary) (Log := Log) (S := S)) (reply : A)
    (supported : (reply, after) ∈ support ((evaluate implementation
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.lift (Log := Log) work)).run before)) :
    after.1.2 = before.1.2 ∧
      ((reply, after.1.1), after.2) ∈ support
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation) (work.run before.1.1)).run before.2) := by
  unfold evaluate RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.lift at supported
  simp only [StateT.run, simulateQ_map, map_apply, Functor.map_map, support_map, Set.mem_image] at supported
  obtain ⟨actual, reached, same⟩ := supported
  have replyEq := congrArg Prod.fst same
  have stateEq := congrArg Prod.snd same
  change actual.1.1 = reply at replyEq
  change ((actual.1.2, before.1.2), actual.2) = after at stateEq
  rw [← stateEq, ← replyEq]
  exact ⟨rfl, reached⟩

private theorem whole_support
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : Factor A) (before after : Whole (Auxiliary := Auxiliary) (Log := Log) (S := S)) (reply : A)
    (supported : (reply, after) ∈ support ((evaluate implementation work).run before)) :
    ((reply, after.1), after.2) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation) (work.run before.1)).run before.2) := by
  unfold evaluate at supported
  simp only [StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨actual, reached, same⟩ := supported
  have pulled := congrArg (fun result => ((result.1, result.2.1), result.2.2)) same
  change actual = ((reply, after.1), after.2) at pulled
  rw [← pulled]
  exact reached

private theorem retain_witness
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (completed : agreement.BeaconAgreement) (work : Factor A)
    (before after : Whole (Auxiliary := Auxiliary) (Log := Log) (S := S)) (reply : A)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.Witness implementation completed before.2.2)
    (supported : (reply, after) ∈ support ((evaluate implementation work).run before)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.Witness implementation completed after.2.2 := by
  have actual := whole_support implementation work before after reply supported
  have kept := RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.program_prefix implementation
    (work.run before.1) before.2 ((reply, after.1), after.2) actual
  have scopedRun := RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope.program implementation
    (work.run before.1) before.2 ((reply, after.1), after.2) actual
  obtain ⟨root, present, pending, requested, replied, resumed, cleared, ordinal, command, opening, reached⟩ := prior
  exact ⟨root, RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.retained kept root present,
    pending, requested, replied, resumed, cleared, ordinal.trans scopedRun.position.symm,
    command.trans scopedRun.active.symm, opening.trans scopedRun.opening.symm, reached⟩

private theorem evaluate_map
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (observe : A → B) (work : Factor A) :
    evaluate implementation (observe <$> work) = observe <$> evaluate implementation work := by
  simp only [map_eq_pure_bind, evaluate_bind, evaluate_pure]

private theorem pure_reply
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (value reply : A) (before after : Whole (Auxiliary := Auxiliary) (Log := Log) (S := S))
    (supported : (reply, after) ∈ support ((evaluate implementation (pure value : Factor A)).run before)) : reply = value := by
  rw [evaluate_pure, StateT.run_pure, mem_support_pure_iff] at supported
  exact congrArg Prod.fst supported

private theorem collapsed (reply : RustM RegistrationBeaconRecordExecutor.Result) (completed : registration.CompletedBeacon)
    (returned : RegistrationNativeFinishFactor.collapse reply = .ok (some completed)) : reply = .ok (.Ok completed) := by
  cases reply with
  | fail error | div => cases returned
  | ok result => cases result with
    | Err error => cases RustM.ok.inj returned
    | Ok actual =>
      have equal : actual = completed := Option.some.inj (RustM.ok.inj returned)
      subst actual
      rfl

private theorem first_tape (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (initial : registration.BeaconInitialKdf) (before after : Whole (Auxiliary := Auxiliary) (Log := Log) (S := S))
    (reply : RustM RegistrationBeaconRecordExecutor.Result)
    (supported : (reply, after) ∈ support ((evaluate implementation
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.firstRecord
        (n := n) (mlSource := source) (E := E) setup wire note initial)).run before)) :
    after.1.2 = before.1.2 ++ [note (.beaconFirstRecord initial reply)] := by
  unfold evaluate RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.firstRecord at supported
  simp only [StateT.run, bind_pure_comp, simulateQ_map, map_apply, Functor.map_map, support_map, Set.mem_image] at supported
  obtain ⟨actual, _reached, same⟩ := supported
  have replyEq := congrArg Prod.fst same
  have tapeEq := congrArg (fun result => result.2.1.2) same
  change actual.1.1 = reply at replyEq
  change before.1.2 ++ [note (.beaconFirstRecord initial actual.1.1)] = after.1.2 at tapeEq
  rw [replyEq] at tapeEq
  exact tapeEq.symm

private theorem after_success (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (effect : RustM agreement.AgreementEffect) (completed : registration.CompletedBeacon)
    (before after : Whole (Auxiliary := Auxiliary) (Log := Log) (S := S))
    (supported : (.ok (some completed), after) ∈ support ((evaluate implementation
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAgreement
        (n := n) (mlSource := source) (E := E) setup wire note effect)).run before)) :
    ∃ agreed initial, effect = .ok (.BeaconComplete agreed) ∧
      registration.begin_beacon_completion agreed = .ok initial ∧
      after.1.2 = before.1.2 ++ [note (.beaconFirstRecord initial (.ok (.Ok completed)))] := by
  cases effect with
  | fail error | div =>
    dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAgreement] at supported
    have impossible := pure_reply implementation _ (RustM.ok (some completed)) before after supported
    cases impossible
  | ok effect => cases effect with
    | BeaconComplete agreed =>
      unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAgreement at supported
      dsimp only at supported
      cases began : registration.begin_beacon_completion agreed with
      | fail error | div =>
        simp only [began] at supported
        have impossible := pure_reply implementation _ (RustM.ok (some completed)) before after supported
        cases impossible
      | ok initial =>
        simp only [began] at supported
        rw [evaluate_map, StateT.run_map, support_map] at supported
        obtain ⟨actual, reached, same⟩ := supported
        have replyEq := congrArg Prod.fst same
        have stateEq := congrArg Prod.snd same
        change RegistrationNativeFinishFactor.collapse actual.1 = .ok (some completed) at replyEq
        change actual.2 = after at stateEq
        have original := collapsed actual.1 completed replyEq
        have tape := first_tape setup wire note implementation initial before actual.2 actual.1 reached
        rw [original, stateEq] at tape
        exact ⟨agreed, initial, rfl, began, tape⟩
    | _ =>
      dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAgreement] at supported
      have impossible := RustM.ok.inj (pure_reply implementation (RustM.ok none) (RustM.ok (some completed)) before after supported)
      cases impossible

/-- Successful actual observed agreement/first-record execution derives the original root receipt and the exact same reached first-record descriptor before terminal installation. -/
theorem accepted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (completed : registration.CompletedBeacon) (before after : Whole (Auxiliary := Auxiliary) (Log := Log) (S := S))
    (supported : (.ok (some completed), after) ∈ support ((evaluate implementation
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.accepted
        (n := n) (E := E) setup wire note owner oneTime authenticated)).run before)) :
    ∃ agreed initial, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.Witness implementation agreed after.2.2 ∧
      registration.begin_beacon_completion agreed = .ok initial ∧
      after.1.2 = before.1.2 ++ [note (.beaconFirstRecord initial (.ok (.Ok completed)))] := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.accepted at supported
  rw [evaluate_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨effect, middle⟩, called, suffix⟩ := supported
  obtain ⟨agreed, initial, effectEq, began, tape⟩ := after_success setup wire note implementation effect completed middle after suffix
  obtain ⟨sameLog, actual⟩ := lift_support implementation _ before middle effect called
  rw [effectEq] at actual
  have witnessed := agreement setup implementation owner oneTime authenticated
    before.1.1 middle.1.1 before.2 middle.2 agreed actual
  have retained := retain_witness implementation agreed _ middle after (RustM.ok (some completed)) witnessed suffix
  rw [sameLog] at tape
  exact ⟨agreed, initial, retained, began, tape⟩

private theorem after_authentication (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (completed : registration.CompletedBeacon) (before after : Whole (Auxiliary := Auxiliary) (Log := Log) (S := S))
    (supported : (.ok (.finished (some completed)), after) ∈ support ((evaluate implementation
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication
        (n := n) (E := E) setup wire note owner oneTime reply)).run before)) :
    ∃ agreed initial, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.Witness implementation agreed after.2.2 ∧
      registration.begin_beacon_completion agreed = .ok initial ∧
      after.1.2 = before.1.2 ++ [note (.beaconFirstRecord initial (.ok (.Ok completed)))] := by
  cases reply with
  | fail error | div =>
    dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication] at supported
    have impossible := pure_reply implementation _ (RustM.ok (RegistrationNativeFinishFactor.Ending.finished (some completed))) before after supported
    cases impossible
  | ok result => cases result with
    | Err control =>
      cases control with
      | Rejected _ =>
        dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication] at supported
        have impossible := RustM.ok.inj (pure_reply implementation (RustM.ok RegistrationNativeFinishFactor.Ending.rejected) (RustM.ok (RegistrationNativeFinishFactor.Ending.finished (some completed))) before after supported)
        cases impossible
      | Aborted _ =>
        dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication] at supported
        have impossible := RustM.ok.inj (pure_reply implementation (RustM.ok (RegistrationNativeFinishFactor.Ending.finished none)) (RustM.ok (RegistrationNativeFinishFactor.Ending.finished (some completed))) before after supported)
        cases impossible
    | Ok authenticated =>
      dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication] at supported
      rw [evaluate_map, StateT.run_map, support_map] at supported
      obtain ⟨⟨inner, reached⟩, innerAt, equal⟩ := supported
      simp only [Prod.mk.injEq] at equal
      obtain ⟨replied, rfl⟩ := equal
      have innerEq : inner = .ok (some completed) := by
        cases inner with
        | fail error | div => cases replied
        | ok value => cases replied; rfl
      subst innerEq
      exact accepted setup wire note implementation owner oneTime authenticated completed before reached innerAt

/-- The whole actual observed Beacon body derives its original pre-clear root occurrence and exact same successful first-record Stage through the mandatory authentication prefix. -/
theorem body (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (packet : core.option.Option registration.ResponsePacket) (completed : registration.CompletedBeacon)
    (before after : Whole (Auxiliary := Auxiliary) (Log := Log) (S := S))
    (supported : (.ok (.finished (some completed)), after) ∈ support ((evaluate implementation
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body
        (n := n) (E := E) setup wire note pending packet owner oneTime)).run before)) :
    ∃ agreed initial, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.Witness implementation agreed after.2.2 ∧
      registration.begin_beacon_completion agreed = .ok initial ∧
      after.1.2 = before.1.2 ++ [note (.beaconFirstRecord initial (.ok (.Ok completed)))] := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body at supported
  rw [evaluate_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, middle⟩, called, suffix⟩ := supported
  obtain ⟨agreed, initial, witnessed, began, tape⟩ := after_authentication setup wire note implementation
    owner oneTime reply completed middle after suffix
  have sameLog := (lift_support implementation _ before middle reply called).1
  rw [sameLog] at tape
  exact ⟨agreed, initial, witnessed, began, tape⟩

/-- Literal original collector execution of the whole observed Beacon body supplies the source root receipt and its exact first-record note; local state is not added to the collector backend. -/
theorem body_run (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (packet : core.option.Option registration.ResponsePacket) (completed : registration.CompletedBeacon)
    (environment nextEnvironment : EnvState Auxiliary) (past later : List Log) (before after : S × Trace (S := S))
    (supported : ((.ok (.finished (some completed)), (nextEnvironment, later)), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body
          (n := n) (E := E) setup wire note pending packet owner oneTime).run (environment, past))).run before)) :
    ∃ agreed initial, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.Witness implementation agreed after.2 ∧
      registration.begin_beacon_completion agreed = .ok initial ∧
      later = past ++ [note (.beaconFirstRecord initial (.ok (.Ok completed)))] := by
  apply body setup wire note implementation owner oneTime pending packet completed ((environment, past), before) ((nextEnvironment, later), after)
  unfold evaluate
  simp only [StateT.run]
  rw [support_map]
  exact ⟨((.ok (.finished (some completed)), (nextEnvironment, later)), after), supported, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut.agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut.accepted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut.body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut.body

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut.body_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut.body_run
