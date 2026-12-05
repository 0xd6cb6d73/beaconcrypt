-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality
/-! The complete literal selected initial stage has the same public ideal AST after equal-length application replacement. Original source allocation, signer/encoder receipts, mutable P, World installation, native failures and nonce refusal remain present. No unchanged-J, slot-origin or cryptographic distance conclusion is asserted here. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedStage
open BeaconcryptCore.Refinement
open CtxRomAuth
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler (Source Public Allowed Safe compile ctx ctx_safe ctx_program selected_safe)
variable {n : Nat} {P E S A B : Type}

private theorem bind_safe (work : StateT S (OracleComp (Source n)) A) (next : A → StateT S (OracleComp (Source n)) B)
    (first : Safe work) (later : ∀ value, Safe (next value)) : Safe (work >>= next) := by
  intro before
  rw [StateT.run_bind]
  exact allQueriesSatisfy_bind (first before) (fun result => later result.1 result.2)
private theorem world_safe (work : OracleComp (EnvEffects n) A) :
    AllQueriesSatisfy (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world work) Allowed := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) ih

variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n)
    (placeholder : ratchet.RatchetMaterial)

noncomputable def following
    (completed : RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result) :
    StateT (PublicState P) (OracleComp (Source n)) (Option (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8)))) :=
  match completed with
  | none => pure none
  | some completed => do
    let published ← RegistrationNativePlatformServerPublication.continueResult completed fun response =>
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
        (simulateQ (RegistrationNativePlatformPublicationCompiler.target source (fun _ => none) sign writer)
          (RegistrationNativePlatformPublicationCompiler.program response))
    let installed ← StateT.lift (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world
      (RegistrationHiddenInstall.after control reference.slot published))
    pure (some installed)

private theorem following_safe (completed : RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result) :
    Safe (following source sign writer control reference completed) := by
  cases completed with
  | none => intro before; trivial
  | some completed =>
    unfold following
    apply bind_safe
    · cases completed with
      | fail error | div => intro before; trivial
      | ok result => cases result with
        | Err previous => intro before; trivial
        | Ok response => exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.lower_safe _
    · intro published
      apply bind_safe
      · intro before
        simp only [StateT.run_lift, bind_pure_comp]
        apply (isQueryBound_map_iff _ _ () _ _).mpr
        exact world_safe _
      · intro _ before
        trivial

/-- Public ideal interpretation of the exact actual selected source stage, with its source certificate constructed internally. -/
noncomputable def selected (initial : RegistrationBoundKeySchedule.PublicInitial) :
    StateT (PublicState P) (OracleComp (Public n)) (Option (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8)))) := fun before =>
  compile ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected source allocation helper sign writer control initial reference placeholder).run before)
    (selected_safe source allocation helper sign writer control initial reference placeholder before)

noncomputable def normal (initial : RegistrationBoundKeySchedule.PublicInitial) :
    StateT (PublicState P) (OracleComp (Public n)) (Option (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8)))) := fun before => do
  let completed ← simulateQ ctx (RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.record
    (fun bytes size => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (allocation bytes size))
    (fun request => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (RegistrationNativePlatformSourceCompletion.writeWith helper request))
    initial placeholder reference.nonce RegistrationBoundPublication.fixedSeed before)
  compile ((following source sign writer control reference completed.1).run completed.2)
    (following_safe source sign writer control reference completed.1 completed.2)

/-- The actual selected source stage is its exact original initial record followed by the same actual receipt-aware publication and World installation. -/
theorem selected_normal (initial : RegistrationBoundKeySchedule.PublicInitial) :
    selected source allocation helper sign writer control reference placeholder initial =
      normal source allocation helper sign writer control reference placeholder initial := by
  funext before
  let record := ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
    (fun bytes size => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (allocation bytes size))
    (fun request => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (RegistrationNativePlatformSourceCompletion.writeWith helper request))
    initial placeholder reference.nonce RegistrationBoundPublication.fixedSeed).run before)
  have recordSafe := RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.record_safe
    (fun bytes size => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (allocation bytes size))
    (fun request => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (RegistrationNativePlatformSourceCompletion.writeWith helper request))
    initial placeholder reference.nonce RegistrationBoundPublication.fixedSeed before
  have actual : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected source allocation helper sign writer control initial reference placeholder).run before = (do
    let completed ← simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx record
    (following source sign writer control reference completed.1).run completed.2) := rfl
  unfold selected
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.compile_congr actual _
    (allQueriesSatisfy_bind (ctx_safe record recordSafe) (fun completed => following_safe source sign writer control reference completed.1 completed.2))]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.compile_bind _ _ (ctx_safe record recordSafe)
    (fun completed => following_safe source sign writer control reference completed.1 completed.2), ctx_program]
  rfl

/-- Equal-length application alternatives yield the identical whole selected source ideal AST, retaining original signing receipts/P and all failure/refusal/installation paths. -/
theorem application_equal (initial : RegistrationBoundKeySchedule.PublicInitial) (right : Slice U8)
    (same : initial.application.length = right.length) :
    selected source allocation helper sign writer control reference placeholder initial =
      selected source allocation helper sign writer control reference placeholder {initial with application := right} := by
  rw [selected_normal, selected_normal]
  funext before
  unfold normal
  have record := RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality.record_application
    (fun bytes size => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (allocation bytes size))
    (fun request => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (RegistrationNativePlatformSourceCompletion.writeWith helper request))
    initial right same placeholder reference.nonce RegistrationBoundPublication.fixedSeed before
  rw [record]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedStage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedStage.selected_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedStage.selected_normal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedStage.application_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealSelectedStage.application_equal
