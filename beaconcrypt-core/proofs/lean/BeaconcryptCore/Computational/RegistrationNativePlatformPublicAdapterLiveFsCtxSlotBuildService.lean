-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialComplete
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSchedule

/-! The actual Server schedule and complete first-record body feed the original Rust-valued frontend service ABI. A temporary internal bit records only an outer component refusal, using a pure failure reply while the frontend returns its reached token/control state. Original Rust failures remain distinct. The final frontend wrapper recovers the outer optional result after fresh state merge; this bit is neither a caller hypothesis nor the upper client flag. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

private abbrev Result := RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)

private theorem pure_apply {A S : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

private def finishService (before : Bool)
    (outcome : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState))) :
    RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × Bool :=
  match outcome with
  | none => (.div, true)
  | some result => (result, before)

private theorem finish_service_exact (before : Bool)
    (outcome : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState))) :
    (finishService before outcome).2 = (before || outcome.isNone) ∧
      (outcome = none → (finishService before outcome).1 = .div) ∧
      (∀ result, outcome = some result → finishService before outcome = (result, before)) := by
  cases outcome <;> cases before <;> simp [finishService]

private noncomputable def afterSchedule (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (scheduled : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) pqxdh.ServerState)) :
    ServiceM n source P KemSK (Option Result) :=
  match scheduled with
  | .fail error => pure (some (.fail error))
  | .div => pure (some .div)
  | .ok (.Err previous) => pure (some (.ok (.Err previous)))
  | .ok (.Ok pending) => Completion.fromInitial decode allocation recordWriter credential writer control pending

/-- The literal schedule runs once before the complete first-record body and retains outer refusal separately from every original Rust result. -/
noncomputable def service (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) : ServiceM n source P KemSK
      (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState))) := do
    let scheduled ← serverSchedule crypto (reference, initial)
    afterSchedule decode allocation recordWriter credential writer control scheduled

/-- The full service run retains the actual scheduled reply and reached Word before continuing its real body. -/
theorem service_run (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : State n source P KemSK) :
    ((service crypto decode allocation recordWriter credential writer control reference initial).run before) =
      (do
        let scheduled ← (serverSchedule crypto (reference, initial)).run before
        (afterSchedule decode allocation recordWriter credential writer control scheduled.1).run scheduled.2) := by
  simp only [service, StateT.run_bind]

private noncomputable def abiService (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) (alloc.vec.Vec U8) :=
  fun control reference initial seen =>
    finishService seen <$> service crypto decode allocation recordWriter credential writer control reference initial

private theorem abi_service_run (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (seen : Bool) :
    (abiService (n := n) (KemSK := KemSK) crypto decode allocation recordWriter credential writer
      control reference initial).run seen =
      finishService seen <$> service crypto decode allocation recordWriter credential writer control reference initial := rfl

private theorem after_schedule_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (scheduled : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) pqxdh.ServerState))
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Option Result × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source true decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((afterSchedule decode allocation recordWriter credential writer control scheduled).run before))).run ctx)) :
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
          allocation recordWriter credential writer control pending before ctx held result supported

/-- The actual scheduled completion service derives all REAL post-prefix facts from the same reached schedule and full body. -/
theorem service_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source true decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((service crypto decode allocation recordWriter credential writer control reference initial).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [service_run] at supported
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨scheduled, scheduledSupported, continued⟩ := supported
  exact after_schedule_prefix decode ctxCrypto key crypto world stop direction ordinal
    allocation recordWriter credential writer control scheduled.1.1 scheduled.1.2 scheduled.2
    (server_schedule_prefix true decode ctxCrypto key crypto world stop direction ordinal
      (reference, initial) before ctx held scheduled scheduledSupported) result continued

private noncomputable def adHash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
    (ServiceM n source P KemSK) := fun request => do
  let digest ← responseHash (RegistrationInputs.hashBytes request)
  pure (.Some (RegistrationAuthenticationShared.digestArray digest))

private noncomputable def present (keyId : U64) : ServiceM n source P KemSK Bool :=
  worldWork (effects (.inr (.peerPresent keyId)))

/-- The literal original frontend starts its private refusal bit false and retains its actual returned token/control state even on component refusal. -/
noncomputable def frontend (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) :
    StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (ServiceM n source P KemSK) (Option (RustM (Option (U64 × alloc.vec.Vec U8)))) := fun before => do
  let finished ← ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
    (fun request => StateT.lift (adHash request))
    (fun pin => StateT.lift (pure (.ok (.Some pin))))
    (StateT.lift (platformWork reservePeer))
    (fun keyId => StateT.lift (present keyId))
    (abiService crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
      credential writer) handle application).run before).run false
  pure ((if finished.2 then none else some finished.1.1), finished.1.2)

/-- Actual Build uses the original one-use frontend and fresh reached-state merge, with its private component refusal recovered only after that body returns. -/
noncomputable def build (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) :
    ServiceM n source P KemSK (Option (RustM (Option (U64 × alloc.vec.Vec U8)))) :=
  frontendWork (frontend crypto decode allocation credential reservePeer helper writer handle application)

/-- Complete Build merges the actual returned frontend over the actual reached Native, retaining provider, every old receipt, root cache and original current-only masks. -/
theorem build_run (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) :
    (build crypto decode allocation credential reservePeer helper writer handle application).run before =
      (do
        let started := maskNative before.1.1
        let result ← ((frontend crypto decode allocation credential reservePeer helper writer handle application).run
          (frontendPart started.server)).run ((started, before.1.2), before.2)
        let current := maskNative result.2.1.1
        let committed := {current with server := withFrontend current.server result.1.2}
        pure (result.1.1, ((maskNative committed, result.2.1.2), result.2.2))) := by
  unfold build
  exact frontend_work_run (frontend crypto decode allocation credential reservePeer helper writer handle application) before

/-- Application cancellation keeps the original one-use take result and performs no callback or component refusal. -/
theorem frontend_cancel (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    (frontend (n := n) (KemSK := KemSK) crypto decode allocation credential reservePeer helper writer handle none).run before =
      pure (some (.ok none), (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).2) := by
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before with
  | mk ready current =>
      cases ready <;> simp [StateT.run, frontend, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build, pure_apply, taken]

/-- A missing or consumed token returns the original absence result without reaching any service or changing the private refusal bit. -/
theorem frontend_unavailable (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (empty : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).1 = none) :
    (frontend (n := n) (KemSK := KemSK) crypto decode allocation credential reservePeer helper writer handle application).run before =
      pure (some (.ok none), (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).2) := by
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before with
  | mk ready current => cases ready with
    | none => simp [StateT.run, frontend, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build, pure_apply, taken]
    | some ready => simp [taken] at empty

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.service

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.service_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.service_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.service_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.service_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.frontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.build_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.build_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.frontend_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.frontend_cancel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.frontend_unavailable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.frontend_unavailable

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.service includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.serverSchedule,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.fromInitial]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.service_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.server_schedule_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.frontend includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.service,
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceCompletion.writeWith]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.frontend excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.build_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontend_work_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withFrontend,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative]
