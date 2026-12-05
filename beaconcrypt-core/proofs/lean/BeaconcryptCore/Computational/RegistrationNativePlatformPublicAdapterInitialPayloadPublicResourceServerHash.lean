-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServer
import BeaconcryptCore.Computational.RegistrationNativePlatformServerMaterialCaps
/-! Actual moved-token Build hash accounting follows the current five frontend requests. Pure full-pin selection, owned transcript hashing and each known, nonselected or selected source service are bounded separately. Full native platform state and every cancellation, refusal, failure and publication continuation remain in the source tree. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash
open BeaconcryptCore.Refinement
open RegistrationNativePlatformBoundCompiler (PublicState)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash (StageHash)
open CtxRomAuth
variable {n : Nat} {P E S A : Type}

def ServerHash : (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).Domain → Prop
  | .inl _ => False
  | .inr query => StageHash query

noncomputable instance : DecidablePred (ServerHash (n := n)) := Classical.decPred _

/-- The literal Stage embedding preserves each actual hash request and every continuation. -/
theorem stage (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (budget : Nat) (bounded : work.IsQueryBoundP StageHash budget) :
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage work).IsQueryBoundP ServerHash budget := by
  apply RawCtxSourceOpen.simulate_bound _ StageHash _ work budget bounded
  intro query
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage,
    isQueryBoundP_query_iff, ServerHash]
  by_cases hit : StageHash query <;> simp only [hit, ite_true, ite_false, true_implies, Nat.zero_lt_succ, false_implies]

private theorem pin (current : session.ServerAuthenticationPin) (before : PublicState P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
      (RegistrationNativePlatformServerRestrictedService.pin current)).run before).IsQueryBoundP (StageHash (n := n)) 0 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
    RegistrationNativePlatformServerRestrictedService.pin
  exact isQueryBoundP_pure _ _ _

/-- The concrete owned transcript hash has at most one reached public hash, including request failure outcomes. -/
theorem adHash (pending : registration.ServerAdHash) (before : PublicState P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
      (RegistrationNativePlatformServerRestrictedService.adHash pending)).run before).IsQueryBoundP (StageHash (n := n)) 1 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
    RegistrationNativePlatformServerRestrictedService.adHash RegistrationServerAdHash.runWith
  cases requested : pending.request with
  | fail error | div => exact isQueryBoundP_pure _ _ _
  | ok request =>
    simp only [StateT.run, bind_pure_comp]
    change (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects ((fun digest => (pending.resume (.Some (RegistrationAuthenticationShared.digestArray digest)), before)) <$> (((RegistrationNativePlatformEffectCompiler.Spec n).query
      (.inl (.inr (.hash (RegistrationInputs.hashBytes request))))) : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) _))).IsQueryBoundP (StageHash (n := n)) 1
    simpa only [simulateQ_map, isQueryBoundP_map_iff, simulateQ_spec_query,
      RegistrationNativePlatformNativeBuildBills.effectCost, PqxdhRecordLiftInterface.effectKind, ite_true] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.effects (n := n)
        (.inl (.inr (.hash (RegistrationInputs.hashBytes request))))

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool) (selectedSlot : Nat) (knownKeys : Nat → CtxKey)
    (placeholder : ratchet.RatchetMaterial)

variable (qSign : Nat) (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
include signing

/-- Each of the actual five Build controller leaves has at most four public hashes; the material dictionary adds zero. -/
theorem target (query : RegistrationNativePlatformServerFrontendProgram.Spec.Domain) (before : PublicState P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n) source view failure allocation erased helper sign writer reserve
      selectedSlot knownKeys placeholder query).run before).IsQueryBoundP ServerHash 4 := by
  cases query with
  | adHash pending =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain, StateT.run,
      simulateQ_map, isQueryBoundP_map_iff]
    exact (stage _ 1 (adHash pending before.1)).mono (by decide : 1 ≤ 4)
  | pin current =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain, StateT.run,
      simulateQ_map, isQueryBoundP_map_iff]
    exact (stage _ 0 (pin current before.1)).mono (by decide : 0 ≤ 4)
  | reserve =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain, StateT.run,
      simulateQ_map, isQueryBoundP_map_iff]
    apply (stage _ 0 ?_).mono (by decide : 0 ≤ 4)
    apply RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.lower
    simpa only [RegistrationNativePlatformBoundCompiler.liftPlatform, StateT.run, Weighted, isQueryBound_map_iff] using
      RegistrationNativePlatformNativeBuildBills.compile_zero (n := n) .hash reserve before.1.2
  | present keyId =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run_lift,
      bind_pure_comp, isQueryBoundP_map_iff, isQueryBoundP_query_iff, ServerHash, StageHash,
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.EffectWork,
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.CapabilityWork, false_implies]
  | service control initial message =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run_bind,
      StateT.run_lift, bind_pure_comp, bind_map_left]
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨by simp only [ServerHash, not_false_eq_true, true_or], ?_⟩
    intro choice
    simp only [ServerHash, ite_false]
    cases choice with
    | none => exact isQueryBoundP_pure _ _ _
    | some choice =>
      apply stage
      exact RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.dispatch
        source view failure allocation erased helper sign writer qSign signing selectedSlot knownKeys control initial placeholder choice before

private theorem target_nonpin (query : RegistrationNativePlatformServerFrontendProgram.Spec.Domain)
    (before : PublicState P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n) source view failure allocation erased helper sign writer reserve
      selectedSlot knownKeys placeholder query).run before).IsQueryBoundP ServerHash
        (if RegistrationNativePlatformServerFrontendRequestBounds.NonPin query then 4 else 0) := by
  cases query with
  | pin current =>
    simp only [RegistrationNativePlatformServerFrontendRequestBounds.NonPin, ite_false,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain, StateT.run,
      simulateQ_map, isQueryBoundP_map_iff]
    exact stage _ 0 (pin current before.1)
  | adHash pending => exact target source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder qSign signing (.adHash pending) before
  | reserve => exact target source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder qSign signing .reserve before
  | present keyId => exact target source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder qSign signing (.present keyId) before
  | service control initial message => exact target source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder qSign signing (.service control initial message) before

omit signing primitive in
private theorem weighted_iff {I : Type} {spec : OracleSpec I}
    (work : OracleComp spec A) (predicate : I → Prop) [DecidablePred predicate] (budget : Nat) :
    Weighted (fun query => if predicate query then 1 else 0) work budget ↔ work.IsQueryBoundP predicate budget := by
  unfold Weighted IsQueryBoundP
  apply isQueryBound_congr
  · intro query available
    by_cases hit : predicate query
    · simp only [hit, ite_true, not_true_eq_false, false_or]
      omega
    · simp [hit]
  · intro query available
    by_cases hit : predicate query <;> simp only [hit, ite_true, ite_false, Nat.sub_zero]

/-- The complete literal one-use Build has a derived sixteen-hash allowance before any source outcome is observed. -/
theorem build (handle : Nat) (application : Option (Slice U8)) (front : RegistrationServerMaterialFrontend.State)
    (before : PublicState P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.build (n := n) source view failure allocation erased helper sign writer reserve
      selectedSlot knownKeys placeholder handle application front).run before).IsQueryBoundP ServerHash 16 := by
  apply (weighted_iff _ ServerHash 16).mp
  apply PqxdhRecordLiftCtxProgramBounds.weighted_run
    (fun query => if RegistrationNativePlatformServerFrontendRequestBounds.NonPin query then 4 else 0) _ _ _ 16 before
  · exact PqxdhRecordLiftCtxProgramBounds.weighted_indicator
      RegistrationNativePlatformServerFrontendRequestBounds.NonPin 4 _ 4
      (RegistrationNativePlatformServerFrontendRequestBounds.program_nonpin handle application front)
  · intro query current
    exact (weighted_iff _ ServerHash _).mpr
      (target_nonpin source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder qSign signing query current)

/-- The actual native Build response projection retains the original twenty-hash public envelope with all persistent source state intact. -/
theorem native {mldsa : RegistrationNativeMldsa.Source} (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicFrontend.State mldsa P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native (n := n) source view failure allocation erased helper sign writer reserve
      selectedSlot knownKeys placeholder handle application).run before).IsQueryBoundP ServerHash 20 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native, StateT.run, isQueryBoundP_map_iff]
  exact (build source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder qSign signing handle application
    before.1.1.server ((before.1.1.environment.receipts, before.1.2), before.2)).mono (by decide : 16 ≤ 20)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash.stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash.stage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash.target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash.target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash.build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash.adHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash.adHash
