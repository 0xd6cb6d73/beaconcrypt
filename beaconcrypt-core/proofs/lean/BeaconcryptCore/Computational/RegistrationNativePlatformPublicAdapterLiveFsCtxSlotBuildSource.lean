-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotBuildFrame

/-! The literal Server service factors at its actual schedule result before the same native completion body. Original callbacks, all Rust branches and the complete reached state remain intact. Local capability source cases use the existing original primitive contracts and local prefix; selected freshness belongs to the internal nonce-stop assembly, not to a final caller whole-run premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source}
variable {P KemSK E I Reader Response : Type} {base : OracleSpec I}
section Native
variable [primitive : AdapterSealPrimitive.Operations]

/-- The checked source first-record body uses exactly the original stateful record helper, including its postreply marker. -/
theorem from_initial_actual
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (credential : RegistrationNativeMldsa.Credential source)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) :
    Completion.sourceFromInitial (n := n) setup codec view failure allocation erased
      (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control pending =
      RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH setup codec view failure allocation)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH setup codec erased)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.writeRecordH helper)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH credential)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH writer)
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installKernelH control pending := by
  unfold Completion.sourceFromInitial
  have actual : Initial.nativeWriter (RegistrationNativePlatformSourceCompletion.writeWith helper) =
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.writeRecordH helper :
        record_effects.RecordWriteRequest → RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
          (n := n) (source := source) (P := P) (KemSK := KemSK) _) := by
    funext request
    exact native_writer_actual helper request
  rw [actual]

/-- The original native schedule continuation preserves every Rust branch and enters only the same successful completion body. -/
noncomputable def sourceAfterSchedule
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (credential : RegistrationNativeMldsa.Credential source)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (scheduled : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) pqxdh.ServerState)) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult scheduled
    (Completion.sourceFromInitial setup codec view failure allocation erased
      (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control)

/-- The actual original native service runs its schedule once and continues at that genuine reached full Word. -/
theorem source_service_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (credential : RegistrationNativeMldsa.Credential source)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildServiceH setup codec credential view failure allocation erased
      helper writer control reference initial).run before = (do
        let scheduled ← (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverScheduleH setup.source (reference, initial)).run before
        (sourceAfterSchedule setup codec view failure allocation erased credential helper writer control scheduled.1).run scheduled.2) := by
  have body := funext (fun pending => from_initial_actual (n := n) setup codec view failure allocation erased
    credential helper writer control pending)
  have replaced := congrArg (fun continuation =>
    ((do
      let scheduled ← RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverScheduleH setup.source (reference, initial)
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult scheduled continuation).run before)) body
  calc
    _ = (do
      let scheduled ← RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverScheduleH setup.source (reference, initial)
      sourceAfterSchedule setup codec view failure allocation erased credential helper writer control scheduled).run before := replaced.symm
    _ = _ := by rw [StateT.run_bind]

end Native

/-- The compiled completed schedule value retains every original Rust branch and sends only its actual pending capability to the existing first-record body. -/
noncomputable def afterSchedule (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (scheduled : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) pqxdh.ServerState)) :
    ServiceM n source P KemSK (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState))) :=
  match scheduled with
  | .fail error => pure (some (.fail error))
  | .div => pure (some .div)
  | .ok (.Err previous) => pure (some (.ok (.Err previous)))
  | .ok (.Ok pending) => Completion.fromInitial decode allocation
      (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control pending

/-- The actual compiled service runs the same schedule once and uses the exact completed-value continuation at its reached full Word. -/
theorem service_run (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK) :
    (Build.service crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
      credential writer control reference initial).run before = (do
        let scheduled ← (serverSchedule crypto (reference, initial)).run before
        (afterSchedule decode allocation credential helper writer control scheduled.1).run scheduled.2) := by
  rw [Build.service_run]
  rfl

/-- This local completed-value condition is automatic on original Rust failures and known constructors; selected freshness must be derived by initialized nonce stopping. -/
def ScheduleFresh (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (scheduled : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) pqxdh.ServerState)) : Prop :=
  match scheduled with
  | .ok (.Ok pending) => match pending.material with
      | .known _ => True
      | .hidden nonce => nonce ∉ ctx.selected.1.usedNonces
  | _ => True

section LocalSource
variable [primitive : AdapterSealPrimitive.Operations]

/-- Each given completed capability restores its original full native continuation under the existing local known/fresh source conditions; no whole-service promise is a premise. -/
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
    (held : PrefixInv key (next, ctx) before) (fresh : ScheduleFresh ctx scheduled) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Known.source true decode setup.source.crypto key)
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
        rcases pending with ⟨state, kernel, context, logical, sequence, material⟩
        cases material with
        | known material =>
            simpa [afterSchedule, sourceAfterSchedule, RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
              RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
              RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful, projectPending, Initial.sourcePending] using
              (Completion.from_initial_known_source setup codec view converted failure length decode world stop direction ordinal
                allocation erased (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control key
                ⟨state, kernel, context, logical, sequence, .known material⟩ material before next ctx held)
        | hidden nonce =>
            simpa [afterSchedule, sourceAfterSchedule, RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
              RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
              RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful, projectPending, Initial.sourcePending] using
              (Completion.from_initial_hidden_fresh_source setup codec view converted failure length decode world stop direction ordinal
                allocation erased (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control key
                ⟨state, kernel, context, logical, sequence, .hidden nonce⟩ nonce before next ctx held fresh)

end LocalSource

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.from_initial_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.from_initial_actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.sourceAfterSchedule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.sourceAfterSchedule

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.source_service_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.source_service_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.afterSchedule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.afterSchedule

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.service_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.service_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.ScheduleFresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.ScheduleFresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.after_schedule_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.after_schedule_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.source_service_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.from_initial_actual,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_writer_actual]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.afterSchedule includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.fromInitial,
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceCompletion.writeWith]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.afterSchedule excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectPending,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.after_schedule_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_known_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_hidden_fresh_source]
