-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase
/-! The current selected Server stage submits only joined source Slice plaintexts. Public hashing, reservation, signing, publication and installation add no target plaintext; all actual failures and states are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open AdaptiveCtxDynamicKnownBounds (PlaintextCost)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds (StagePrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase (Sized)
open RegistrationNativePlatformBoundCompiler (PublicState)
variable {n : Nat} {P E S A : Type}

def StageSized (maximum : Nat) : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain → Prop
  | .inl _ => True
  | .inr query => Sized maximum query

theorem stage_free_sized (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (maximum : Nat) (free : work.IsQueryBoundP StagePrivate 0) : work.AllQueriesSatisfy (StageSized maximum) := by
  classical
  have noPrivate : work.AllQueriesSatisfy (fun query => ¬ StagePrivate query) :=
    (isQueryBoundP_zero_iff work _).mp (by simpa only [not_not] using free)
  apply noPrivate.mono
  intro query absent
  cases query with
  | inl effect => trivial
  | inr query =>
    rcases query with ((coin | (hash | input)) | raw) | known <;>
      simp_all [StageSized, StagePrivate, Sized, PlaintextCost, AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost, IsPrivate]

private theorem lower_sized (work : StateT S (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A) (before : S) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work).run before).AllQueriesSatisfy (StageSized (n := n) Usize.max) :=
  stage_free_sized _ Usize.max (RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.lower work before)

theorem ctx_program (work : OracleComp Spec A) (bounded : work.AllQueriesSatisfy (Sized Usize.max)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx (n := n)) work).AllQueriesSatisfy (StageSized (n := n) Usize.max) := by
  apply RegistrationNativePlaintextPredicates.simulate_queries _ _ _ work bounded
  intro query fits
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx, AllQueriesSatisfy,
    isQueryBound_query_iff, StageSized] using fits

private theorem publish
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (completed : RustM RegistrationServerRecordExecutor.Result) (before : PublicState P) :
    ((RegistrationNativePlatformServerPublication.continueResult completed fun response =>
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
        (simulateQ (RegistrationNativePlatformPublicationCompiler.target source (fun _ => none) sign writer)
          (RegistrationNativePlatformPublicationCompiler.program response))).run before).AllQueriesSatisfy (StageSized (n := n) Usize.max) := by
  cases completed with
  | fail error | div => trivial
  | ok value => cases value with
    | Err previous => trivial
    | Ok response => exact lower_sized _ before

private theorem install (control : pqxdh.ServerState) (slot : PqxdhRecordLiftInterface.Slot n)
    (published : RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8))) :
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world
      (RegistrationHiddenInstall.after control slot published)).AllQueriesSatisfy (StageSized (n := n) Usize.max) := by
  apply stage_free_sized _ Usize.max
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ _ 0 (isQueryBoundP_false _ 0)
  intro query
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world,
    isQueryBoundP_query_iff, StagePrivate, false_implies]

/-- One complete selected initial publication and installation makes at most one private call, independently of every ordinary record count. -/
theorem selected
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n)
    (placeholder : ratchet.RatchetMaterial) (before : PublicState P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected source allocation helper sign writer
      control initial reference placeholder).run before).AllQueriesSatisfy (StageSized (n := n) Usize.max) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected
  simp only [StateT.run_bind]
  apply allQueriesSatisfy_bind (ctx_program _ (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase.record _ _ _ _ _ _ before))
  rintro ⟨optional, after⟩
  cases optional with
  | none => trivial
  | some completed =>
    simp only [StateT.run_bind]
    apply allQueriesSatisfy_bind (publish source sign writer completed after)
    rintro ⟨published, current⟩
    simpa only [StateT.run_lift, StateT.run_pure, bind_pure_comp, AllQueriesSatisfy, isQueryBound_map_iff] using install control reference.slot published

variable [primitive : AdapterSealPrimitive.Operations]

/-- Known and nonselected branches keep their literal source bodies; only the selected reference can consume the one private initial-record allowance. -/
theorem branch
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) (before : PublicState P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch source view failure allocation erased helper sign writer
      selectedSlot knownKeys control initial placeholder choice).run before).AllQueriesSatisfy (StageSized (n := n) Usize.max) := by
  cases choice with
  | known output =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.known, StateT.run_map, AllQueriesSatisfy, isQueryBound_map_iff]
    exact lower_sized _ before
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_left same] using
        selected source allocation helper sign writer control initial reference placeholder before
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_right same,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.other, StateT.run_map, AllQueriesSatisfy, isQueryBound_map_iff]
      exact lower_sized _ before

/-- The separate private nonce-stop coordinate adds no query and retains the complete one-call charge across every native outcome. -/
theorem dispatch
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) (before : PublicState P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch source view failure allocation erased helper sign writer
      selectedSlot knownKeys control initial placeholder choice).run before).AllQueriesSatisfy (StageSized (n := n) Usize.max) := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch, StateT.run, AllQueriesSatisfy, isQueryBound_map_iff] using
    branch source view failure allocation erased helper sign writer selectedSlot knownKeys control initial placeholder choice before.1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage.StageSized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage.StageSized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage.stage_free_sized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage.stage_free_sized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage.ctx_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage.ctx_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage.selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage.branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage.branch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage.dispatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage.dispatch
