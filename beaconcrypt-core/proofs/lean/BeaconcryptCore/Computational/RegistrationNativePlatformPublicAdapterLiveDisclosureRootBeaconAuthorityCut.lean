-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureResponseAuthority
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBeaconBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
/-! The actual reached Beacon first-record initializer inherits the binding from the SAME mandatory Finish authentication prefix. The literal ML verification request is retained below both source-state layers, with no root-byte inversion, Ed-signature gate or assumed prefix success. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthorityCut
open BeaconcryptCore.Refinement
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E Auxiliary A B Log S : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev RootSpec := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Trace := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace S
local notation "Factor" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.M (mlSource := source) (E := E) n KemSK Auxiliary Log
abbrev Local := EnvState Auxiliary × List Log
abbrev Whole := Local (Auxiliary := Auxiliary) (Log := Log) × (S × Trace (S := S))

open RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut (evaluate)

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


/-- Flattening keeps the exact actual mutable Env and original collected backend underneath response authentication. -/
noncomputable def authentication (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl RegistrationAuthenticationExecutor.Spec (StateT (EnvState Auxiliary × (S × Trace (S := S))) ProbComp) :=
  (QueryImpl.mapStateTBase
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.authentication (n := n) (E := E) (source := source) setup)).flattenStateT

private theorem authentication_support (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (pending : registration.BeaconPending) (packet : core.option.Option registration.ResponsePacket)
    (before after : Whole (Auxiliary := Auxiliary) (Log := Log) (S := S)) (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (supported : (reply, after) ∈ support ((evaluate implementation
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.lift
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.authentication
          (n := n) (E := E) (source := source) setup) (RegistrationResponseExecutor.begin pending packet)))).run before)) :
    after.1.2 = before.1.2 ∧
      (reply, (after.1.1, after.2)) ∈ support ((simulateQ (authentication (Auxiliary := Auxiliary) setup implementation)
        (RegistrationResponseExecutor.begin pending packet)).run (before.1.1, before.2)) := by
  obtain ⟨tape, actual⟩ := lift_support implementation _ before after reply supported
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT] at actual
  rw [support_map] at actual
  rcases actual with ⟨result, reached, same⟩
  have state := congrArg (fun value => (value.1.1, (value.1.2, value.2))) same
  change result = (reply, (after.1.1, after.2)) at state
  rw [state] at reached
  exact ⟨tape, reached⟩

/-- A reached current first record derives its binding from the same actual accepted Finish response, through the original agreement and initial constructor. -/
theorem accepted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (completed : registration.CompletedBeacon) (before after : Whole (Auxiliary := Auxiliary) (Log := Log) (S := S))
    (supported : (.ok (some completed), after) ∈ support ((evaluate implementation
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.accepted
        (n := n) (E := E) setup wire note owner oneTime authenticated)).run before)) :
    ∃ agreed initial, registration.begin_beacon_completion agreed = .ok initial ∧
      initial.agreement = agreed ∧ agreed.binding = authenticated.binding ∧
      after.1.2 = before.1.2 ++ [note (.beaconFirstRecord initial (.ok (.Ok completed)))] := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.accepted at supported
  rw [evaluate_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨effect, middle⟩, called, suffix⟩ := supported
  obtain ⟨agreed, initial, effectEq, began, tape⟩ := after_success setup wire note implementation effect completed middle after suffix
  obtain ⟨sameLog, actual⟩ := lift_support implementation _ before middle effect called
  rw [effectEq] at actual
  have lowered : (.ok (.BeaconComplete agreed), middle.1.1) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement
        (n := n) (E := E) setup owner oneTime) (RegistrationAgreementExecutor.beacon authenticated)).run before.1.1) := by
    apply OracleComp.support_simulateQ_run'_subset
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation) _ before.2
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst actual
  have abstract : .ok (.BeaconComplete agreed) ∈ support (RegistrationAgreementExecutor.beacon authenticated) := by
    apply OracleComp.support_simulateQ_run'_subset
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement (n := n) (E := E) setup owner oneTime) _ before.1.1
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst lowered
  have binding := RegistrationAgreementExecutor.beacon_binding authenticated agreed abstract
  rw [sameLog] at tape
  exact ⟨agreed, initial, began, (RegistrationNativePlatformPublicAdapterLiveDisclosureBeaconBirth.pending agreed initial began).1, binding, tape⟩

private theorem after_authentication (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (completed : registration.CompletedBeacon) (before after : Whole (Auxiliary := Auxiliary) (Log := Log) (S := S))
    (supported : (.ok (.finished (some completed)), after) ∈ support ((evaluate implementation
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication
        (n := n) (E := E) setup wire note owner oneTime reply)).run before)) :
    ∃ authenticated agreed initial, reply = .ok (.Ok authenticated) ∧
      registration.begin_beacon_completion agreed = .ok initial ∧
      initial.agreement = agreed ∧ agreed.binding = authenticated.binding ∧
      after.1.2 = before.1.2 ++ [note (.beaconFirstRecord initial (.ok (.Ok completed)))] := by
  cases reply with
  | fail error | div =>
    dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication] at supported
    have impossible := pure_reply implementation _ _ before after supported
    cases impossible
  | ok result => cases result with
    | Err control =>
      cases control <;>
      · dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication] at supported
        have impossible := pure_reply implementation _ _ before after supported
        cases impossible
    | Ok authenticated =>
      dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.afterAuthentication] at supported
      rw [map_eq_bind_pure_comp, evaluate_bind, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨reply, between⟩, called, suffix⟩ := supported
      simp only [Function.comp_apply, evaluate_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at suffix
      obtain ⟨same, rfl⟩ := suffix
      cases reply with
      | fail error | div => cases same
      | ok value =>
        cases same
        obtain ⟨agreed, initial, began, literal, binding, tape⟩ := accepted setup wire note implementation owner oneTime authenticated completed before _ called
        exact ⟨authenticated, agreed, initial, rfl, began, literal, binding, tape⟩

/-- The SAME successful observed first-record descriptor retains the original pending pin and a literal pinned ML verification returning true after the actual mutable authentication prefix. -/
theorem body_some (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (packet : registration.ResponsePacket) (completed : registration.CompletedBeacon)
    (before after : Whole (Auxiliary := Auxiliary) (Log := Log) (S := S))
    (supported : (.ok (.finished (some completed)), after) ∈ support ((evaluate implementation
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body
        (n := n) (E := E) setup wire note pending (.Some packet) owner oneTime)).run before)) :
    ∃ agreed initial request middle checked,
      registration.begin_beacon_completion agreed = .ok initial ∧ initial.agreement = agreed ∧
      initial.agreement.binding.server_pin = pending.binding.server_pin ∧
      request.public_key = initial.agreement.binding.server_pin.public_key ∧
      request.signature = packet.signature ∧ request.context = beaconcrypt_core.authentication.SIGNING_CONTEXT ∧
      (true, checked) ∈ support (((authentication (Auxiliary := Auxiliary) setup implementation) (.mldsa request)).run middle) ∧
      after.1.2 = before.1.2 ++ [note (.beaconFirstRecord initial (.ok (.Ok completed)))] := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body at supported
  rw [evaluate_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, between⟩, called, suffix⟩ := supported
  obtain ⟨authenticated, agreed, initial, replied, began, literal, binding, tape⟩ :=
    after_authentication setup wire note implementation owner oneTime reply completed between after suffix
  rw [replied] at called
  obtain ⟨sameLog, actual⟩ := authentication_support setup implementation pending (.Some packet) before between _ called
  obtain ⟨_control, _packet, pin, request, middle, checkedState, key, signature, context, checked⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureResponseAuthority.some_cut (authentication (Auxiliary := Auxiliary) setup implementation)
      pending packet (before.1.1, before.2) (between.1.1, between.2) authenticated actual
  have samePin : initial.agreement.binding.server_pin = pending.binding.server_pin := by
    rw [literal, binding, pin]
  rw [sameLog] at tape
  exact ⟨agreed, initial, request, middle, checkedState, began, literal, samePin,
    key.trans (congrArg (fun value : session.ServerAuthenticationPin => value.public_key) samePin.symm),
    signature, context, checked, tape⟩

/-- The literal collected ML callback evaluates the actual source verifier and changes none of its Env/backend/receipt state. -/
theorem mldsa_run (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (request : registration.MldsaVerificationRequest) (before : EnvState Auxiliary × (S × Trace (S := S))) :
    ((authentication setup implementation) (.mldsa request)).run before =
      pure (RegistrationAuthenticationShared.verifyMldsa source.verify request, before) := by
  simp only [authentication, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.authentication,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.oldLower,
    RegistrationNativeBeaconPhaseCommutation.authentication, StateT.run, StateT.monad_pure_def, StateT.pure,
    simulateQ_pure, StateT.mk, map_pure]

/-- Whole literal factor support identifies the SAME first-record binding and actual successful ML-verification result; neither an ideal verifier nor an independent agreement/root is substituted. -/
theorem body_some_run (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (packet : registration.ResponsePacket) (completed : registration.CompletedBeacon)
    (environment nextEnvironment : EnvState Auxiliary) (past later : List Log) (before after : S × Trace (S := S))
    (supported : ((.ok (.finished (some completed)), (nextEnvironment, later)), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body
          (n := n) (E := E) setup wire note pending (.Some packet) owner oneTime).run (environment, past))).run before)) :
    ∃ agreed initial request,
      registration.begin_beacon_completion agreed = .ok initial ∧ initial.agreement = agreed ∧
      initial.agreement.binding.server_pin = pending.binding.server_pin ∧
      request.public_key = initial.agreement.binding.server_pin.public_key ∧
      request.signature = packet.signature ∧ request.context = beaconcrypt_core.authentication.SIGNING_CONTEXT ∧
      RegistrationAuthenticationShared.verifyMldsa source.verify request = true ∧
      later = past ++ [note (.beaconFirstRecord initial (.ok (.Ok completed)))] := by
  have actual : (.ok (.finished (some completed)), ((nextEnvironment, later), after)) ∈ support
      ((evaluate implementation (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body
        (n := n) (E := E) setup wire note pending (.Some packet) owner oneTime)).run ((environment, past), before)) := by
    unfold evaluate
    simp only [StateT.run]
    rw [support_map]
    exact ⟨((.ok (.finished (some completed)), (nextEnvironment, later)), after), supported, rfl⟩
  obtain ⟨agreed, initial, request, middle, checked, began, literal, binding, key, signature, context, verified, tape⟩ :=
    body_some setup wire note implementation owner oneTime pending packet completed ((environment, past), before) ((nextEnvironment, later), after) actual
  rw [mldsa_run, mem_support_pure_iff] at verified
  exact ⟨agreed, initial, request, began, literal, binding, key, signature, context, (congrArg Prod.fst verified).symm, tape⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthorityCut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthorityCut.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthorityCut.accepted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthorityCut.body_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthorityCut.body_some

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthorityCut.mldsa_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthorityCut.mldsa_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthorityCut.body_some_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthorityCut.body_some_run
