-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServer
/-! Application replacement in the literal Server Build program under any Server leaf interpretation whose transcript-hash leaf ignores the private application.

`FrontendPreparationEquality` proves that the one-use preparation of the actual Server frontend (take, pin, lookup, preflight, occupancy, owned transcript hash, reservation) gives the same result for two equal-length applications, except that the accepted service descriptor carries the new application, when the transcript-hash leaf is the concrete restricted source operation. Here the same statement is proved for an arbitrary interpretation `H` of the Server frontend leaves, assuming only `AdHashApplication H`: replacing the application recorded in a pending transcript-hash request changes the resulting public initial descriptor by exactly that replacement. The other leaves (pin, occupancy, reservation, service) are arbitrary.

The hypothesis is then discharged for the literal masked Server compiler `StageServer.target`, whose transcript-hash leaf is the restricted source hash lowered into the stage effects. Consequently the whole Build program with application `right`, interpreted by `StageServer.target`, is the common preparation for `left` followed by the literal service resumption of the prepared descriptor with its application replaced by `right` (`program_application`). Every refusal, failure and state update of the preparation is retained; only the accepted descriptor's application field changes. No cryptographic or execution premise is involved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare
open BeaconcryptCore.Refinement
open RegistrationNativePlatformServerFrontendProgram (Spec)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore (Prepared)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput (lookupApplication initialApplication adApplication)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality (application)
open RegistrationServerMaterialFrontend (State token)
open RegistrationServerReferenceRoot (Ready)
open RegistrationPublicationKernelErasure (mapOk)
variable {S J : Type} {spec : OracleSpec.{0,0} J}

/-- The transcript-hash leaf of `H` sees the application only as data carried into the public initial descriptor. -/
def AdHashApplication (H : QueryImpl Spec (StateT S (OracleComp spec))) : Prop :=
  ∀ (replacement : Slice U8) (pending : registration.ServerAdHash),
    (fun reply : RegistrationServerAdHash.Result => mapOk RegistrationBoundKeySchedule.publicInitial <$> reply) <$>
        H (.adHash (adApplication replacement pending)) =
      (fun reply : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState) =>
        mapOk (initialApplication replacement) <$> reply) <$>
        ((fun reply : RegistrationServerAdHash.Result => mapOk RegistrationBoundKeySchedule.publicInitial <$> reply) <$>
          H (.adHash pending))

private theorem rust_map_fail {X Y : Type} (f : X → Y) (error : Error) :
    f <$> (RustM.fail error : RustM X) = RustM.fail error := rfl

private theorem rust_map_div {X Y : Type} (f : X → Y) :
    f <$> (RustM.div : RustM X) = RustM.div := rfl

section Generic
variable (H : QueryImpl Spec (StateT S (OracleComp spec))) (hash : AdHashApplication H)
include hash

/-- Occupancy, transcript hashing and reservation keep every result and change only the accepted descriptor's application. -/
theorem afterOccupancy (control : pqxdh.ServerState) (lookup : peer.CompletionLookup)
    (message : RegistrationNativeRelatedFamily.Message) (right : Slice U8)
    (same : lookup.application.val.length = right.val.length) (occupied : Bool) (before : State) :
    simulateQ H (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterOccupancy control
        (lookupApplication right lookup) message occupied before) =
      application right <$>
        simulateQ H (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterOccupancy control lookup message
          occupied before) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterOccupancy
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationGate.resume lookup right same occupied]
  cases lookup.resume occupied
  all_goals simp only [rust_map_fail, rust_map_div, RawCtxMaterialInterpretation.rust_map_ok,
    mapOk, simulateQ_pure, map_pure, application]
  all_goals cases ‹core.result.Result registration.ServerAdHash pqxdh.ServerState›
  all_goals simp only [simulateQ_pure, map_pure, application, simulateQ_bind,
    RegistrationNativePlatformServerFrontendProgram.adHash, simulateQ_spec_query, map_bind]
  all_goals rename_i selected
  all_goals dsimp only [RegistrationNativePlatformServerFrontendProgram.Reply]
  all_goals rw [← bind_map_left
    (fun reply : RegistrationServerAdHash.Result => mapOk RegistrationBoundKeySchedule.publicInitial <$> reply)
    (H (.adHash (adApplication right selected)))
    (fun reply => simulateQ H
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterResult control message reply before)),
    hash right selected]
  all_goals simp only [bind_map_left, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationEquality.afterResult,
    simulateQ_map]

omit hash in
private theorem lookup_application (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (registration : peer.ConsumedRegistration) (left : Slice U8) (lookup : peer.CompletionLookup)
    (began : peer.begin_completion_lookup control pin registration left = .ok (.Ok lookup)) : lookup.application = left := by
  obtain ⟨next, nextRun⟩ := BeaconcryptCore.PanicFreedom.server_next_key_id_ok control
  cases next with
  | Err error => simp only [peer.begin_completion_lookup, nextRun, bind_tc_ok] at began; cases began
  | Ok keyId =>
    simp only [peer.begin_completion_lookup, nextRun, bind_tc_ok] at began
    cases began
    rfl

/-- Repeated-pin failure, lookup, sizing and occupancy queries are identical for equal-length applications under `H`. -/
theorem afterPin (control : pqxdh.ServerState) (ready : Ready) (left right : Slice U8)
    (same : left.val.length = right.val.length)
    (current : RustM (core.option.Option session.ServerAuthenticationPin)) (before : State) :
    simulateQ H (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin control ready right current before) =
      application right <$>
        simulateQ H (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin control ready left current
          before) := by
  cases current with
  | fail error => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, simulateQ_pure, map_pure, application]
  | div => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, simulateQ_pure, map_pure, application]
  | ok answer => cases answer with
    | none => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, simulateQ_pure, map_pure, application]
    | some pin =>
      have relation := RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.begin control pin (token ready) left right
      cases began : peer.begin_completion_lookup control pin (token ready) left with
      | fail error =>
        rw [began] at relation
        change peer.begin_completion_lookup control pin (token ready) right = .fail error at relation
        simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, began, relation, simulateQ_pure, map_pure, application]
      | div =>
        rw [began] at relation
        change peer.begin_completion_lookup control pin (token ready) right = .div at relation
        simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, began, relation, simulateQ_pure, map_pure, application]
      | ok answer => cases answer with
        | Err previous =>
          rw [began] at relation
          change peer.begin_completion_lookup control pin (token ready) right = .ok (.Err previous) at relation
          simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, began, relation, simulateQ_pure, map_pure, application]
        | Ok lookup =>
          have appEq := lookup_application control pin (token ready) left lookup began
          rw [began] at relation
          change peer.begin_completion_lookup control pin (token ready) right = .ok (.Ok (lookupApplication right lookup)) at relation
          simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.afterPin, began, relation,
            RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.request]
          cases requested : lookup.request with
          | fail error => simp only [simulateQ_pure, map_pure, application]
          | div => simp only [simulateQ_pure, map_pure, application]
          | ok keyId =>
            have sizes := (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.preflight left right same keyId).symm
            by_cases fits : RegistrationServerSdkSource.preflight left keyId = true
            · simp only [sizes, ite_eq_left fits, simulateQ_bind, map_bind]
              apply bind_congr
              intro occupied
              exact afterOccupancy H hash control lookup ready.reference right (by simpa only [appEq] using same) occupied before
            · simp only [sizes, ite_eq_right fits, simulateQ_pure, map_pure, application]

/-- The repeated pin query and all later preparation leaves agree at equal lengths under `H`. -/
theorem complete (ready : Ready) (left right : Slice U8) (same : left.val.length = right.val.length) (before : State) :
    simulateQ H (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.complete ready right before) =
      application right <$> simulateQ H
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.complete ready left before) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.complete, simulateQ_bind, map_bind]
  apply bind_congr
  intro current
  exact afterPin H hash before.control ready left right same current before

/-- The full literal one-use preparation under `H` has the same result and state for equal-length applications; only an accepted descriptor's application changes. -/
theorem prepare (handle : Nat) (left right : Slice U8) (same : left.val.length = right.val.length) (before : State) :
    simulateQ H (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare handle (some right) before) =
      application right <$>
        simulateQ H (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare handle (some left) before) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare
  cases RegistrationServerMaterialFrontend.take handle before with
  | mk selected current => cases selected with
    | none => simp only [simulateQ_pure, map_pure, application]
    | some ready => exact complete H hash ready left right same current

/-- The whole literal Server Build program with application `right`, interpreted by `H`, is the common preparation for `left` followed by the literal resumption with the accepted application replaced by `right`. -/
theorem program_application (handle : Nat) (left right : Slice U8) (same : left.val.length = right.val.length) (before : State) :
    simulateQ H ((RegistrationNativePlatformServerFrontendProgram.program handle (some right)).run before) =
      (simulateQ H (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.prepare handle (some left) before) >>=
        fun prepared => simulateQ H (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume
          (application right prepared))) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationSource.program_source, simulateQ_bind,
    prepare H hash handle left right same before, bind_map_left]

end Generic

/-- Resuming an accepted descriptor is exactly the material service leaf followed by the literal final control update. -/
theorem resume_demand (H : QueryImpl Spec (StateT S (OracleComp spec))) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (message : RegistrationNativeRelatedFamily.Message) (before : State) :
    simulateQ H (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume (.demand control initial message before)) =
      (fun published => RegistrationNativePlatformServerMaterialFrontend.finish published before) <$> H (.service control initial message) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.resume, simulateQ_map,
    RegistrationNativePlatformServerFrontendProgram.service, simulateQ_spec_query]

private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {T X Y : Type}
    (observe : X → Y) (work : StateT T M X) (before : T) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

section Target
variable {n : Nat} {P E : Type}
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

omit primitive in
/-- The source transcript-hash runner ignores the private application except as carried data, for every hash interpretation. -/
private theorem runWith_application {m : Type → Type} [Monad m] [LawfulMonad m]
    (hash : registration.HashRequest → m RegistrationServerAdHash.DigestReply) (replacement : Slice U8)
    (pending : registration.ServerAdHash) :
    (fun reply : RegistrationServerAdHash.Result => mapOk RegistrationBoundKeySchedule.publicInitial <$> reply) <$>
        RegistrationServerAdHash.runWith hash (adApplication replacement pending) =
      (fun reply : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState) =>
        mapOk (initialApplication replacement) <$> reply) <$>
        ((fun reply : RegistrationServerAdHash.Result => mapOk RegistrationBoundKeySchedule.publicInitial <$> reply) <$>
          RegistrationServerAdHash.runWith hash pending) := by
  unfold RegistrationServerAdHash.runWith
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.adRequest]
  cases pending.request with
  | fail error => simp only [map_pure]; rfl
  | div => simp only [map_pure]; rfl
  | ok request =>
    simp only [map_bind, map_pure, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.adResume]

/-- The literal masked Server compiler's transcript-hash leaf ignores the private application except as carried data. -/
theorem target_hash :
    AdHashApplication (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n) source view failure allocation
      erased helper sign writer reserve selectedSlot knownKeys placeholder) := by
  intro replacement pending
  have natural : ∀ {X Y : Type} (f : X → Y)
      (work : StateT (RegistrationNativePlatformBoundCompiler.PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) X),
      f <$> (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage
          (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain
            (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work)) :
          StateT (RegistrationNativePlatformBoundCompiler.PublicState P × Bool)
            (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n)) X) =
        RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage
          (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain
            (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower (f <$> work))) := by
    intro X Y f work
    funext before
    simp only [map_apply, RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower, StateT.run, simulateQ_map, Functor.map_map]
    rfl
  have inner : ∀ pending : registration.ServerAdHash,
      (fun reply : RegistrationServerAdHash.Result => mapOk RegistrationBoundKeySchedule.publicInitial <$> reply) <$>
          RegistrationNativePlatformServerRestrictedService.adHash (n := n) (Platform := P) (adApplication replacement pending) =
        (fun reply : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState) =>
          mapOk (initialApplication replacement) <$> reply) <$>
          ((fun reply : RegistrationServerAdHash.Result => mapOk RegistrationBoundKeySchedule.publicInitial <$> reply) <$>
            RegistrationNativePlatformServerRestrictedService.adHash (n := n) (Platform := P) pending) := fun pending => by
    unfold RegistrationNativePlatformServerRestrictedService.adHash
    exact runWith_application _ replacement pending
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, natural, inner]

end Target

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.AdHashApplication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.AdHashApplication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.afterOccupancy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.afterOccupancy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.afterPin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.afterPin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.complete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.prepare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.program_application' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.program_application

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.resume_demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.resume_demand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.target_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildPrepare.target_hash
