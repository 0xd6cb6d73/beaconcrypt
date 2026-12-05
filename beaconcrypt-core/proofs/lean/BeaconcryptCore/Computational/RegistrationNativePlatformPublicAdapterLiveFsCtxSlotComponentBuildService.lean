-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentCompletion
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentAmbient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotBuildSource

/-! The actual Server schedule uses only its original pure bookkeeping and cell/coin program before the all-material component initial body. Literal closed computation equations transfer the exact source and supported-prefix laws, preserving all Rust branches, reached states and the same target keyAt. No selected freshness, caller body/source/poststate certificate, extra root draw or changed runtime operation is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending (Pending)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore (Result)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

private theorem schedule_bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem schedule_pure_apply {S A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

private theorem schedule_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : InitialSpec.Domain) (before : State n source P KemSK) :
    ((serverSchedule kdf request).run before) =
      (fun born => ((match born with | none => .div | some value => initialPending request.2 value),
        recordKindState .ratchetKdf true (recordKindState .initialKdf false before))) <$>
      simulateQ cellQueries (prepareBirth kdf false (before.1.1.roots request.1)) := by
  simp only [serverSchedule, recordKind, referenceHandle, StateT.run, schedule_bind_apply,
    pure_bind, StateT.lift]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  apply bind_congr
  intro born
  cases born <;> rfl

private theorem schedule_interpretation {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (request : InitialSpec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((serverSchedule crypto request).run before))).run ctx =
    (simulateQ (Known.source true decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((serverSchedule crypto request).run before))).run ctx := by
  rw [schedule_run]
  simp only [simulateQ_map, StateT.run_map]
  rw [Component.source_cells, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.source_cells]

/-- The actual Server schedule restores every original branch and full Word/CTX result, with no source or invariant premise. -/
theorem server_schedule_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (request : InitialSpec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    let key := CellService.keyAt crypto world (direction, ordinal)
    (fun result => ((RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (projectPending key) result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((serverSchedule crypto request).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverScheduleH crypto request).run
          (projectState key ctx.2.cache before)) := by
  dsimp only
  rw [schedule_interpretation]
  exact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.server_schedule_source true decode ctxCrypto crypto world stop direction ordinal request before ctx

/-- Actual supported preparation preserves all initialized prefix facts internally, including every old receipt cut. -/
theorem server_schedule_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (request : InitialSpec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (RustM (Result (Pending Kernel)) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((serverSchedule crypto request).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [schedule_interpretation] at supported
  exact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.server_schedule_prefix true decode ctxCrypto key crypto world stop direction ordinal
    request before ctx held result supported

namespace BuildSource
open BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource
variable {n : Nat} {source : RegistrationNativeMldsa.Source}
variable {P KemSK E I Reader Response : Type} {base : OracleSpec I}
private theorem after_schedule_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (scheduled : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) pqxdh.ServerState))
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((afterSchedule decode allocation credential helper writer control scheduled).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  cases scheduled with
  | fail error | div =>
      simp only [afterSchedule, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
  | ok value => cases value with
    | Err previous =>
        simp only [afterSchedule, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact held
    | Ok pending =>
        exact Completion.from_initial_prefix decode ctxCrypto key crypto world stop direction ordinal
          allocation (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control pending before ctx held result supported

/-- The actual scheduled completion service derives all component post-prefix facts from the same reached schedule and full body. -/
theorem service_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((Build.service crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
          credential writer control reference initial).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.service_run] at supported
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨scheduled, scheduledSupported, continued⟩ := supported
  exact after_schedule_prefix decode ctxCrypto key crypto world stop direction ordinal
    allocation credential helper writer control scheduled.1.1 scheduled.1.2 scheduled.2
    (server_schedule_prefix decode ctxCrypto key crypto world stop direction ordinal
      (reference, initial) before ctx held scheduled scheduledSupported) result continued


variable [primitive : AdapterSealPrimitive.Operations]

/-- Each actual completed capability restores its original full native continuation for all material constructors, without selected nonce admission or freshness. -/
theorem after_schedule_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (credential : RegistrationNativeMldsa.Credential source)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (key : CtxKey)
    (scheduled : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) pqxdh.ServerState))
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key (next, ctx) before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((afterSchedule decode allocation credential helper writer control scheduled).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((sourceAfterSchedule setup codec view failure allocation erased credential helper writer control
            (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust (projectPending key) scheduled)).run
              (projectState key ctx.cache before)) := by
  cases scheduled with
  | fail error | div =>
      simp [afterSchedule, sourceAfterSchedule, RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
        RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust]
  | ok value => cases value with
    | Err previous =>
        simp [afterSchedule, sourceAfterSchedule, RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
          RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
          RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful]
    | Ok pending =>
        simpa [afterSchedule, sourceAfterSchedule, RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
          RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
          RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful, projectPending, Initial.sourcePending] using
          (Completion.from_initial_source setup codec view converted failure length decode world stop direction ordinal
            allocation erased (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control key
            pending before next ctx held)


/-- The complete actual service restores the original native marginal at every selected cell, deriving all reached-prefix facts internally without selected nonce admission or freshness. -/
theorem service_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (credential : RegistrationNativeMldsa.Credential source)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK)
    (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) (next, ctx) before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((Build.service setup.source decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
            credential writer control reference initial).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildServiceH setup codec credential view failure allocation
            erased helper writer control reference initial).run (projectState key ctx.cache before)) := by
  dsimp only
  let key := CellService.keyAt setup.source world (direction, ordinal)
  let prefixRun := (simulateQ (Component.source decode setup.source.crypto key)
    (simulateQ (evaluateCells setup.source world stop direction ordinal)
      ((serverSchedule setup.source (reference, initial)).run before))).run (next, ctx)
  let projectPrefix := fun (scheduled : (InitialSpec.Range (reference, initial) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) =>
    ((RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust (projectPending key) scheduled.1.1,
      projectState key scheduled.2.2.cache scheduled.1.2), scheduled.2)
  let continueSource := fun (scheduled :
      ((RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) pqxdh.ServerState) ×
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
        (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))) =>
    (fun result => (some result.1, result.2)) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((BuildSource.sourceAfterSchedule setup codec view failure allocation erased credential helper writer control
          scheduled.1.1).run scheduled.1.2)
  have scheduleLaw := server_schedule_source decode setup.source.crypto setup.source world stop direction ordinal
    (reference, initial) before (next, ctx)
  dsimp only at scheduleLaw
  rw [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.service_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.source_service_run]
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  calc
    _ = (projectPrefix <$> prefixRun) >>= continueSource := by
      rw [bind_map_left]
      apply bind_congr_of_forall_mem_support
      intro scheduled supported
      exact after_schedule_source setup codec view converted failure length decode world stop direction ordinal
        allocation erased credential helper writer control key scheduled.1.1 scheduled.1.2 scheduled.2.1 scheduled.2.2
        (server_schedule_prefix decode setup.source.crypto key setup.source world stop direction ordinal
          (reference, initial) before (next, ctx) held scheduled supported)
    _ = _ := by
      rw [scheduleLaw]
      simp only [bind_map_left, continueSource]


end BuildSource
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.server_schedule_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.server_schedule_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.server_schedule_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.server_schedule_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildSource.service_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildSource.service_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildSource.after_schedule_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildSource.after_schedule_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildSource.service_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildSource.service_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.server_schedule_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_cells,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.server_schedule_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.server_schedule_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_cells,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.server_schedule_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildSource.service_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.server_schedule_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.from_initial_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildSource.after_schedule_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.from_initial_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildSource.service_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.server_schedule_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.server_schedule_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildSource.after_schedule_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.source_service_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildSource.service_source excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.ScheduleFresh,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.after_schedule_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_hidden_fresh_source]
