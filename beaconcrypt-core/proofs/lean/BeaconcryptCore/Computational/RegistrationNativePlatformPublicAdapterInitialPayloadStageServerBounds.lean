-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServer
import BeaconcryptCore.Computational.RegistrationNativePlatformServerMaterialCaps
/-! The actual moved-token Build controller preserves the separate one-call initial-record charge through its literal pin, occupancy, transcript hashing, reservation, material service and response projection. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds
open BeaconcryptCore.Refinement
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds (StagePrivate)
open CtxRomAuth
variable {n : Nat} {P E S A : Type}

def ServerPrivate : (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).Domain → Prop
  | .inl _ => False
  | .inr query => StagePrivate query

instance : DecidablePred (ServerPrivate (n := n)) := fun query => by
  cases query <;> simp only [ServerPrivate] <;> infer_instance

/-- The literal Stage embedding neither loses nor adds private initial-key operations. -/
theorem stage (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (budget : Nat) (bounded : work.IsQueryBoundP StagePrivate budget) :
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage work).IsQueryBoundP ServerPrivate budget := by
  apply RawCtxSourceOpen.simulate_bound _ StagePrivate _ work budget bounded
  intro query
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage,
    isQueryBoundP_query_iff, ServerPrivate]
  by_cases hit : StagePrivate query <;> simp only [hit, ite_true, ite_false, true_implies, Nat.zero_lt_succ, false_implies]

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

/-- Only the actual service leaf can consume the initial-record allowance; native pin, transcript hashing, reservation and occupancy work consume zero. -/
theorem target (query : RegistrationNativePlatformServerFrontendProgram.Spec.Domain) (before : PublicState P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n) source view failure allocation erased helper sign writer reserve
      selectedSlot knownKeys placeholder query).run before).IsQueryBoundP ServerPrivate
        (if RegistrationNativePlatformServerMaterialCaps.IsService query then 1 else 0) := by
  cases query with
  | adHash pending =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain, StateT.run,
      RegistrationNativePlatformServerMaterialCaps.IsService, ite_false]
    apply stage
    simpa only [simulateQ_map, isQueryBoundP_map_iff, StateT.run, RegistrationNativePlatformServerFrontendProgram.Reply] using
      RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.lower
        (RegistrationNativePlatformServerRestrictedService.adHash pending) before.1
  | pin current =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain, StateT.run,
      RegistrationNativePlatformServerMaterialCaps.IsService, ite_false]
    apply stage
    simpa only [simulateQ_map, isQueryBoundP_map_iff, StateT.run, RegistrationNativePlatformServerFrontendProgram.Reply] using
      RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.lower
        (RegistrationNativePlatformServerRestrictedService.pin current) before.1
  | reserve =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain, StateT.run,
      RegistrationNativePlatformServerMaterialCaps.IsService, ite_false]
    apply stage
    simpa only [simulateQ_map, isQueryBoundP_map_iff, StateT.run, RegistrationNativePlatformServerFrontendProgram.Reply] using
      RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.lower
        (RegistrationNativePlatformBoundCompiler.liftPlatform (RegistrationNativePlatformEffectCompiler.compile reserve)) before.1
  | present keyId =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run_lift,
      bind_pure_comp, isQueryBoundP_map_iff, isQueryBoundP_query_iff, ServerPrivate, StagePrivate,
      RegistrationNativePlatformServerMaterialCaps.IsService, ite_false, false_implies]
  | service control initial message =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run_bind,
      StateT.run_lift, bind_pure_comp, bind_map_left, RegistrationNativePlatformServerMaterialCaps.IsService, ite_true]
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨by simp only [ServerPrivate, not_false_eq_true, true_or], ?_⟩
    intro choice
    cases choice with
    | none => exact isQueryBoundP_pure _ _ _
    | some choice =>
      apply stage
      exact RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.dispatch source view failure allocation erased helper sign writer
        selectedSlot knownKeys control initial placeholder choice before

/-- The complete actual one-use Build program reaches at most one private initial-record operation, including all cancellation and native failure paths. -/
theorem build (handle : Nat) (application : Option (Slice U8)) (front : RegistrationServerMaterialFrontend.State)
    (before : PublicState P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.build (n := n) source view failure allocation erased helper sign writer reserve
      selectedSlot knownKeys placeholder handle application front).run before).IsQueryBoundP ServerPrivate 1 := by
  apply (RegistrationNativePlatformServerMaterialCaps.program handle application front).simulateQ_run_StateT_of_step
  · intro query current
    exact target source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder query current

/-- The full current native response projection preserves the explicit initial-record charge and the original persistent platform work. -/
theorem native {mldsa : RegistrationNativeMldsa.Source} (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicFrontend.State mldsa P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native (n := n) source view failure allocation erased helper sign writer reserve
      selectedSlot knownKeys placeholder handle application).run before).IsQueryBoundP ServerPrivate 1 := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native, StateT.run, isQueryBoundP_map_iff] using
    build source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder handle application
      before.1.1.server ((before.1.1.environment.receipts, before.1.2), before.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.stage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.native
