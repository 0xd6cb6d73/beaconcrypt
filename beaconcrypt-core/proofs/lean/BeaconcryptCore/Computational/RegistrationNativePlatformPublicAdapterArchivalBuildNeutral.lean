-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterBuildLoggedPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold
/-! Actual Builder stages preserve the earlier classical capture together with the exact physical publication, one-use token, and returned source objects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
open AdapterPublicServerBuildTrace (Publication Word)
open RegistrationNativePlatformSdkReification (Backend backend)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitive : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
abbrev Spec := RegistrationNativePlatformPublicAdapterBuildProgram.Spec
variable {R : Type}
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {Reader Response : Type}
variable {mlSource : RegistrationNativeMldsa.Source}
variable (coins : QueryImpl unifSpec (StateT P ProbComp))
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (erased : commitment.CommitmentTranscript)
variable (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
variable (view : AdapterPublicWrapperState.MaterialView mlSource KemSK)
local notation "Log" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P
local notation "Base" => StateT P ProbComp
open RegistrationNativePlatformPublicAdapterSourceEvents (Event)
open RegistrationNativePlatformPublicAdapterArchivalCapture (capture)

namespace Generic
variable {T : Type}

omit [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] in
theorem stage (fold : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P → T)
    (neutral : ∀ (previous : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
      (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage),
      fold (previous ++ stages.map Event.stage) = fold previous)
    (initial : registration.ServerInitialKdf) (before : Backend n KemSK × Log) :
    (fun result => (result.1, (result.2.1, fold result.2.2))) <$>
      (RegistrationNativePlatformPublicAdapterBuildStageLog.physical coins setup codec keyView failure allocation helper erased sign writer
        Event.stage initial).run before =
    (fun result => (result.1, (result.2, fold before.2))) <$>
      (RegistrationNativePlatformPublicAdapterBuildPublication.beforeInstall coins setup codec keyView failure allocation helper erased sign writer initial).run before.1 := by
  unfold RegistrationNativePlatformPublicAdapterBuildStageLog.physical
  rw [RegistrationNativePlatformPublicAdapterArchivalStageFold.neutral _ _ fold
    (fun previous query reply => neutral previous _) ]
  rw [RegistrationNativePlatformPublicAdapterBuildStages.interpret]
  rfl

theorem complete (fold : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P → T)
    (neutral : ∀ (previous : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
      (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage),
      fold (previous ++ stages.map Event.stage) = fold previous)
    (original : ContainerOperations (RustT Base)) (self : beaconcrypt_public_wrapper.server.Server) (initial : registration.ServerInitialKdf)
    (before : Backend n KemSK × Log) :
    (fun result => (result.1, (result.2.1, fold result.2.2))) <$>
      (RegistrationNativePlatformPublicAdapterBuildProgramStages.physicalComplete Event.stage coins setup codec keyView failure allocation helper erased sign writer original self initial).run before =
    (fun result => (result.1, (result.2, fold before.2))) <$>
      (RegistrationNativePlatformPublicAdapterBuildComplete.complete coins setup codec keyView failure allocation helper erased sign writer original self initial).run before.1 := by
  let : ContainerOperations (RustT Base) := original
  unfold RegistrationNativePlatformPublicAdapterBuildProgramStages.physicalComplete RegistrationNativePlatformPublicAdapterBuildComplete.complete
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure]
  dsimp only [StateT.run]
  simp only [map_bind, map_pure, bind_assoc, pure_bind]
  have same := stage (fold := fold) (neutral := neutral) coins setup codec keyView failure allocation helper erased sign writer initial before
  simp only [StateT.run] at same
  have mapped := congrArg (fun computation : Base (Publication ×
      (Backend n KemSK × T)) => do
    let result ← computation
    let word ← AdapterPublicServerPublication.afterPublication (m := Base) self result.1
    pure ((result.1, word), result.2)) same
  simpa only [bind_map_left] using mapped

omit primitive [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] in
private theorem lift_fold {S A T : Type} (fold : Log → T) (work : StateT S Base A) (before : S × Log) :
    (fun result => (result.1, (result.2.1, fold result.2.2))) <$>
      ((fun result => (result.1, (result.2, before.2))) <$> work.run before.1) =
    (fun result => (result.1, (result.2, fold before.2))) <$> work.run before.1 := by
  rw [Functor.map_map]

theorem query (fold : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P → T)
    (neutral : ∀ (previous : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
      (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage),
      fold (previous ++ stages.map Event.stage) = fold previous)
    (original : ContainerOperations (RustT Base))
    (selected : Spec.Domain) (before : Backend n KemSK × Log) :
    (fun result => (result.1, (result.2.1, fold result.2.2))) <$>
      (RegistrationNativePlatformPublicAdapterBuildProgramStages.physical Event.stage coins setup codec keyView failure allocation helper erased sign writer view original selected).run before =
    (fun result => (result.1, (result.2, fold before.2))) <$>
      (RegistrationNativePlatformPublicAdapterBuildSource.handler coins setup codec keyView failure allocation helper erased sign writer view original selected).run before.1 := by
  cases selected with
  | inl self => exact lift_fold (fold) _ before
  | inr selected => cases selected with
    | inl pair => exact lift_fold (fold) _ before
    | inr selected => cases selected with
      | inl known => exact lift_fold (fold) _ before
      | inr pair =>
        unfold RegistrationNativePlatformPublicAdapterBuildProgramStages.physical RegistrationNativePlatformPublicAdapterBuildSource.handler
        exact complete (fold := fold) (neutral := neutral) coins setup codec keyView failure allocation helper erased sign writer original pair.1 pair.2 before

theorem program (fold : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P → T)
    (neutral : ∀ (previous : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
      (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage),
      fold (previous ++ stages.map Event.stage) = fold previous)
    (original : ContainerOperations (RustT Base))
    (self : beaconcrypt_public_wrapper.server.Server) (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (data : core.option.Option (Slice U8)) (before : Backend n KemSK × Log) :
    (fun result => (result.1, (result.2.1, fold result.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterBuildProgramStages.physical Event.stage coins setup codec keyView failure allocation helper erased sign writer view original)
        (RegistrationNativePlatformPublicAdapterBuildProgram.program self token data)).run before =
    (fun result => (result.1, (result.2, fold before.2))) <$>
      (RegistrationNativePlatformPublicAdapterBuildSource.program coins setup codec keyView failure allocation helper erased sign writer view original self token data).run before.1 :=
  RegistrationNativePlatformPublicAdapterArchivalStageFold.program _ _ (fold)
    (query (fold := fold) (neutral := neutral) coins setup codec keyView failure allocation helper erased sign writer view original) _ before

variable (views : AdapterPublicWrapperStorage.Views)

theorem active (fold : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P → T)
    (neutral : ∀ (previous : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
      (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage),
      fold (previous ++ stages.map Event.stage) = fold previous)
    (original : ContainerOperations (RustT Base))
    (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (data : core.option.Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P) :
    (fun result => (RegistrationNativePlatformPublicAdapterSourceEvents.outcome result, fold result.2.2.2)) <$>
      RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active coins setup codec keyView failure allocation helper erased writer view views original token data before =
    (fun result => ((Prod.map id RegistrationNativePlatformPublicAdapterSourceRuntime.objects <$> result.1, result.2), fold before.backend.2.2)) <$>
      RegistrationNativePlatformPublicAdapterBuildPhysical.active coins setup codec keyView failure allocation helper erased writer view views original token data
        (RegistrationNativePlatformPublicAdapterSourceEvents.store before) := by
  have same := congrArg (fun computation => computation.run before.backend.2.1)
    (program (fold := fold) (neutral := neutral) coins setup codec keyView failure allocation helper erased
      (RegistrationNativeMldsa.owned mlSource (view.mldsa (platform.arcView before.server.identity).mldsa_identity)) writer view original
      before.server token data (before.backend.1, before.backend.2.2))
  have mapped := congrArg (fun computation => (fun result =>
    ((Prod.map id RegistrationNativePlatformPublicAdapterSourceRuntime.objects <$>
      (RegistrationNativePlatformPublicAdapterBuildPhysical.finish view views
        (RegistrationNativePlatformPublicAdapterSourceEvents.store before)
        (result.1.1.2, (result.1.2.1, result.2))).1,
      (RegistrationNativePlatformPublicAdapterBuildPhysical.finish view views
        (RegistrationNativePlatformPublicAdapterSourceEvents.store before)
        (result.1.1.2, (result.1.2.1, result.2))).2), result.1.2.2)) <$> computation) same
  simp only [RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active,
    RegistrationNativePlatformPublicAdapterBuildPhysical.active, StateT.run_map, Functor.map_map] at mapped ⊢
  refine Eq.trans ?_ mapped
  exact congrArg (fun function => function <$> _) (funext fun result =>
    congrArg (Prod.map id (fold))
    (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.assemble_outcome_log result.1.2.2
      (RegistrationNativePlatformPublicAdapterBuildPhysical.finish view views
        (RegistrationNativePlatformPublicAdapterSourceEvents.store before)
        (result.1.1.2, (result.1.2.1, result.2)))))

theorem active_preserved (fold : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P → T)
    (neutral : ∀ (previous : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
      (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage),
      fold (previous ++ stages.map Event.stage) = fold previous)
    (original : ContainerOperations (RustT Base))
    (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (data : core.option.Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P)
    (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Option PqxdhServerRegistrationPublication.Response))
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active coins setup codec keyView failure allocation helper erased writer view views original token data before)) :
    fold result.2.2.2 = fold before.backend.2.2 := by
  have law := congrArg (fun work => Prod.snd <$> work)
    (active (fold := fold) (neutral := neutral) coins setup codec keyView failure allocation helper erased writer view views original token data before)
  simp only [Functor.map_map] at law
  exact RegistrationNativePlatformPublicAdapterArchivalStageFold.constant_support _ _ _ _ law result supported

theorem run_preserved (fold : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P → T)
    (neutral : ∀ (previous : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
      (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage),
      fold (previous ++ stages.map Event.stage) = fold previous)
    (original : ContainerOperations (RustT Base))
    (handle : Nat) (payload : Option Pqxdh.Bytes)
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P)
    (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Option PqxdhServerRegistrationPublication.Response))
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.run coins setup codec keyView failure allocation helper erased writer view views original handle payload before)) :
    fold result.2.2.2 = fold before.backend.2.2 := by
  unfold RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.run at supported
  cases selected : before.tokens handle with
  | none =>
    simp only [selected, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    rfl
  | some token =>
    simp only [selected] at supported
    cases converted : RegistrationNativeRawAdapter.application payload with
    | none =>
      simp only [converted, support_pure, Set.mem_singleton_iff] at supported
      cases supported
      rfl
    | some app =>
      simp only [converted] at supported
      exact active_preserved (fold := fold) (neutral := neutral) coins setup codec keyView failure allocation helper erased writer view views original token (.Some app)
        (RegistrationNativePlatformPublicAdapterStore.move before handle) result supported

section Configured
variable {Error : Type}
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := mlSource) setup checks)

theorem operation_preserved (fold : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P → T)
    (neutral : ∀ (previous : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
      (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage),
      fold (previous ++ stages.map Event.stage) = fold previous)
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P)
    (handle : Nat) (payload : Option (Slice U8))
    (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Option PqxdhServerRegistrationPublication.Response))
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload)) :
    fold result.2.2.2 = fold before.backend.2.2 :=
  run_preserved (fold := fold) (neutral := neutral) RegistrationNativePlatformMldsaProgram.coins setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) configuration.erased
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) configuration.view configuration.views originalContainers
    handle (payload.map TranscriptAuthParts.absSlice) before result supported

theorem operation (fold : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P → T)
    (neutral : ∀ (previous : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
      (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage),
      fold (previous ++ stages.map Event.stage) = fold previous)
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P)
    (handle : Nat) (payload : Option (Slice U8)) :
    (fun result => (RegistrationNativePlatformPublicAdapterSourceEvents.outcome result,
      fold result.2.2.2)) <$>
      RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload =
    (fun result => (result, fold before.backend.2.2)) <$>
      (RegistrationNativePlatformPublicAdapterSourceEvents.outcome <$>
        RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload) :=
  RegistrationNativePlatformPublicAdapterArchivalStageFold.joint_of_constant _ _ _ _
    (operation_preserved (fold := fold) (neutral := neutral) setup configuration before handle payload)
end Configured

end Generic

omit [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] in
theorem stage (initial : registration.ServerInitialKdf) (before : Backend n KemSK × Log) :
    (fun result => (result.1, (result.2.1, capture view result.2.2))) <$>
      (RegistrationNativePlatformPublicAdapterBuildStageLog.physical coins setup codec keyView failure allocation helper erased sign writer
        Event.stage initial).run before =
    (fun result => (result.1, (result.2, capture view before.2))) <$>
      (RegistrationNativePlatformPublicAdapterBuildPublication.beforeInstall coins setup codec keyView failure allocation helper erased sign writer initial).run before.1 := by
  exact Generic.stage (fold := capture view)
    (neutral := RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages view)
    coins setup codec keyView failure allocation helper erased sign writer initial before

theorem complete (original : ContainerOperations (RustT Base)) (self : beaconcrypt_public_wrapper.server.Server) (initial : registration.ServerInitialKdf)
    (before : Backend n KemSK × Log) :
    (fun result => (result.1, (result.2.1, capture view result.2.2))) <$>
      (RegistrationNativePlatformPublicAdapterBuildProgramStages.physicalComplete Event.stage coins setup codec keyView failure allocation helper erased sign writer original self initial).run before =
    (fun result => (result.1, (result.2, capture view before.2))) <$>
      (RegistrationNativePlatformPublicAdapterBuildComplete.complete coins setup codec keyView failure allocation helper erased sign writer original self initial).run before.1 := by
  exact Generic.complete (fold := capture view)
    (neutral := RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages view)
    coins setup codec keyView failure allocation helper erased sign writer original self initial before

omit primitive [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] in
private theorem lift_fold {S A T : Type} (fold : Log → T) (work : StateT S Base A) (before : S × Log) :
    (fun result => (result.1, (result.2.1, fold result.2.2))) <$>
      ((fun result => (result.1, (result.2, before.2))) <$> work.run before.1) =
    (fun result => (result.1, (result.2, fold before.2))) <$> work.run before.1 := by
  rw [Functor.map_map]

theorem query (original : ContainerOperations (RustT Base))
    (selected : Spec.Domain) (before : Backend n KemSK × Log) :
    (fun result => (result.1, (result.2.1, capture view result.2.2))) <$>
      (RegistrationNativePlatformPublicAdapterBuildProgramStages.physical Event.stage coins setup codec keyView failure allocation helper erased sign writer view original selected).run before =
    (fun result => (result.1, (result.2, capture view before.2))) <$>
      (RegistrationNativePlatformPublicAdapterBuildSource.handler coins setup codec keyView failure allocation helper erased sign writer view original selected).run before.1 := by
  exact Generic.query (fold := capture view)
    (neutral := RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages view)
    coins setup codec keyView failure allocation helper erased sign writer view original selected before

theorem program (original : ContainerOperations (RustT Base))
    (self : beaconcrypt_public_wrapper.server.Server) (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (data : core.option.Option (Slice U8)) (before : Backend n KemSK × Log) :
    (fun result => (result.1, (result.2.1, capture view result.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterBuildProgramStages.physical Event.stage coins setup codec keyView failure allocation helper erased sign writer view original)
        (RegistrationNativePlatformPublicAdapterBuildProgram.program self token data)).run before =
    (fun result => (result.1, (result.2, capture view before.2))) <$>
      (RegistrationNativePlatformPublicAdapterBuildSource.program coins setup codec keyView failure allocation helper erased sign writer view original self token data).run before.1 := by
  exact Generic.program (fold := capture view)
    (neutral := RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages view)
    coins setup codec keyView failure allocation helper erased sign writer view original self token data before

variable (views : AdapterPublicWrapperStorage.Views)

theorem active (original : ContainerOperations (RustT Base))
    (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (data : core.option.Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P) :
    (fun result => (RegistrationNativePlatformPublicAdapterSourceEvents.outcome result, capture view result.2.2.2)) <$>
      RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active coins setup codec keyView failure allocation helper erased writer view views original token data before =
    (fun result => ((Prod.map id RegistrationNativePlatformPublicAdapterSourceRuntime.objects <$> result.1, result.2), capture view before.backend.2.2)) <$>
      RegistrationNativePlatformPublicAdapterBuildPhysical.active coins setup codec keyView failure allocation helper erased writer view views original token data
        (RegistrationNativePlatformPublicAdapterSourceEvents.store before) := by
  exact Generic.active (fold := capture view)
    (neutral := RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages view)
    coins setup codec keyView failure allocation helper erased writer view views original token data before

theorem active_preserved (original : ContainerOperations (RustT Base))
    (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (data : core.option.Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P)
    (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Option PqxdhServerRegistrationPublication.Response))
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active coins setup codec keyView failure allocation helper erased writer view views original token data before)) :
    capture view result.2.2.2 = capture view before.backend.2.2 := by
  exact Generic.active_preserved (fold := capture view)
    (neutral := RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages view)
    coins setup codec keyView failure allocation helper erased writer view views original token data before result supported

theorem run_preserved (original : ContainerOperations (RustT Base))
    (handle : Nat) (payload : Option Pqxdh.Bytes)
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P)
    (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Option PqxdhServerRegistrationPublication.Response))
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.run coins setup codec keyView failure allocation helper erased writer view views original handle payload before)) :
    capture view result.2.2.2 = capture view before.backend.2.2 := by
  exact Generic.run_preserved (fold := capture view)
    (neutral := RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages view)
    coins setup codec keyView failure allocation helper erased writer view views original handle payload before result supported

section Configured
variable {Error : Type}
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := mlSource) setup checks)

theorem operation_preserved
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P)
    (handle : Nat) (payload : Option (Slice U8))
    (result : RegistrationNativePlatformPublicAdapterSourceEvents.Outcome n KemSK R P (Option PqxdhServerRegistrationPublication.Response))
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload)) :
    capture configuration.view result.2.2.2 = capture configuration.view before.backend.2.2 := by
  exact Generic.operation_preserved (fold := capture configuration.view)
    (neutral := RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages configuration.view)
    setup configuration before handle payload result supported

theorem operation
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P)
    (handle : Nat) (payload : Option (Slice U8)) :
    (fun result => (RegistrationNativePlatformPublicAdapterSourceEvents.outcome result,
      capture configuration.view result.2.2.2)) <$>
      RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload =
    (fun result => (result, capture configuration.view before.backend.2.2)) <$>
      (RegistrationNativePlatformPublicAdapterSourceEvents.outcome <$>
        RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload) := by
  exact Generic.operation (fold := capture configuration.view)
    (neutral := RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages configuration.view)
    setup configuration before handle payload

end Configured


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.stage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.complete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.active

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.active_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.active_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.run_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.run_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.operation_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.operation_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.operation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.stage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.complete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.active

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.active_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.active_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.run_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.run_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.operation_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.operation_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildNeutral.Generic.operation
