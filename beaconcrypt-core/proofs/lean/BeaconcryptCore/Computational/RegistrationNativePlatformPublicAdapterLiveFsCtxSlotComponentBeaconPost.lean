-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconContinuation

/-! The original ready and opening outcomes retain every Rust, refusal and success branch. The actual first-record opening feeds the same reached local/observed/Word state to publication or physical abort, with the fixed payload decoder and no selected freshness check. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Every actual opening outcome follows the original physical abort or typed application-installation continuation. -/
noncomputable def afterOpening (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (opened : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted)) :
    InitialOpening.BeaconM n source P KemSK (RustM (Option Pqxdh.Bytes)) :=
  match opened with
  | .fail error => rejectedBase owner (.fail error : RustM (Option Pqxdh.Bytes))
  | .div => rejectedBase owner (.div : RustM (Option Pqxdh.Bytes))
  | .ok (.Err _) => rejectedBase owner (.ok none : RustM (Option Pqxdh.Bytes))
  | .ok (.Ok completed) => installContinuation index owner completed

/-- The literal ready result enters the original first-record opening once and continues on its actual reached state. -/
noncomputable def post (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) :
    InitialOpening.BeaconM n source P KemSK (RustM (Option Pqxdh.Bytes)) :=
  match ready with
  | .fail error => rejectedBase owner (.fail error : RustM (Option Pqxdh.Bytes))
  | .div => rejectedBase owner (.div : RustM (Option Pqxdh.Bytes))
  | .ok none => rejectedBase owner (.ok none : RustM (Option Pqxdh.Bytes))
  | .ok (some value) => do
      let opened ← InitialOpening.initialOpening kdf value
      afterOpening index owner opened

private noncomputable def nativeAfterOpening (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (opened : RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) pqxdh.BeaconAborted)) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.BM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (Option Pqxdh.Bytes)) :=
  match opened with
  | .fail error => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRejectedH owner (.fail error : RustM (Option Pqxdh.Bytes))
  | .div => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRejectedH owner (.div : RustM (Option Pqxdh.Bytes))
  | .ok (.Err _) => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRejectedH owner (.ok none : RustM (Option Pqxdh.Bytes))
  | .ok (.Ok completed) => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconInstallH index owner completed

private theorem post_bind_run {A B : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : InitialOpening.BeaconM n source P KemSK A)
    (next : A → InitialOpening.BeaconM n source P KemSK B)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((work >>= next).run owners).run environment).run before))).run ctx =
      (do let result ← (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              (((work.run owners).run environment).run before))).run ctx
          (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              ((((next result.1.1.1.1).run result.1.1.1.2).run result.1.1.2).run result.1.2))).run result.2) := by
  simp only [simulateQ_bind, StateT.run_bind]

/-- Each actual opening-result continuation restores the full original native local, observed and Word fields plus unchanged CTX from the local incoming prefix and markers. -/
theorem after_opening_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (opened : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    (fun result => ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((afterOpening index owner opened).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((nativeAfterOpening index owner
            (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome
              (InitialOpening.mapCompleted (projectKernel key)) opened)).run owners).run
              (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  cases opened with
  | fail error =>
      exact rejected_base_source decode ctxCrypto key crypto world stop direction ordinal
        owner (.fail error : RustM (Option Pqxdh.Bytes)) owners environment before ctx held
  | div =>
      exact rejected_base_source decode ctxCrypto key crypto world stop direction ordinal
        owner (.div : RustM (Option Pqxdh.Bytes)) owners environment before ctx held
  | ok value =>
      cases value with
      | Err aborted =>
          exact rejected_base_source decode ctxCrypto key crypto world stop direction ordinal
            owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before ctx held
      | Ok completed =>
          exact install_continuation_source decode ctxCrypto key crypto world stop direction ordinal
            index owner completed owners environment before ctx held localMarkers

/-- Every actual opening-result branch preserves the complete reached prefix and detached markers without a caller branch or success certificate. -/
theorem after_opening_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (opened : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((afterOpening index owner opened).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  cases opened with
  | fail error =>
      exact rejected_base_prefix decode ctxCrypto key crypto world stop direction ordinal
        owner (.fail error : RustM (Option Pqxdh.Bytes)) owners environment before ctx held localMarkers result supported
  | div =>
      exact rejected_base_prefix decode ctxCrypto key crypto world stop direction ordinal
        owner (.div : RustM (Option Pqxdh.Bytes)) owners environment before ctx held localMarkers result supported
  | ok value =>
      cases value with
      | Err aborted =>
          exact rejected_base_prefix decode ctxCrypto key crypto world stop direction ordinal
            owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before ctx held localMarkers result supported
      | Ok completed =>
          exact install_continuation_prefix decode ctxCrypto key crypto world stop direction ordinal
            index owner completed owners environment before ctx held localMarkers result supported

/-- Actual ready handling derives all parser, opening and reached-continuation prefix facts internally at the fixed payload decoder. -/
theorem post_prefix
    (key : CtxKey) (ctxCrypto : Pqxdh.Crypto)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((post crypto index owner ready).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  cases ready with
  | fail error =>
      exact rejected_base_prefix _ ctxCrypto key crypto world stop direction ordinal
        owner (.fail error : RustM (Option Pqxdh.Bytes)) owners environment before ctx held localMarkers result supported
  | div =>
      exact rejected_base_prefix _ ctxCrypto key crypto world stop direction ordinal
        owner (.div : RustM (Option Pqxdh.Bytes)) owners environment before ctx held localMarkers result supported
  | ok value =>
      cases value with
      | none =>
          exact rejected_base_prefix _ ctxCrypto key crypto world stop direction ordinal
            owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before ctx held localMarkers result supported
      | some ready =>
          simp only [post] at supported
          rw [post_bind_run] at supported
          obtain ⟨head, headSupport, tailSupport⟩ := OracleComp.mem_support_bind_peel _ _ supported
          have reached := InitialOpening.initial_opening_prefix key ctxCrypto crypto world stop direction ordinal
            ready owners environment before ctx held localMarkers head headSupport
          exact after_opening_prefix _ ctxCrypto key crypto world stop direction ordinal
            index owner head.1.1.1.1 head.1.1.1.2 head.1.1.2 head.1.2 head.2 reached.1 reached.2 result tailSupport

private abbrev NativePostState (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK A : Type) :=
  ((A × RegistrationNativeBeaconFrontend.State source) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH) ×
    (List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)

private def projectPost {A B : Type} (change : A → B) (key : CtxKey)
    (result : (((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) :
    NativePostState n source P KemSK B :=
  (((change result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
    (result.1.2.1, projectState key result.2.2.cache result.1.2.2))

/-- Actual ready and opening-result handling restores the complete original native marginal at the fixed decoder; its supported combined prefix is retained separately. -/
theorem post_source {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before.2)
    (localMarkers : Cache.SourceLocal (CellService.keyAt setup.source world (direction, ordinal))
      before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((((post setup.source index owner ready).run owners).run environment).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconPostH setup wire index owner ready).run owners).run
          (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  dsimp only
  let key := CellService.keyAt setup.source world (direction, ordinal)
  cases ready with
  | fail error =>
      have law := rejected_base_source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key setup.source world stop direction ordinal
        owner (.fail error : RustM (Option Pqxdh.Bytes)) owners environment before ctx held
      simpa only [Functor.map_map, id_map', post,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconPostH, key] using
        congrArg (fun work => Prod.fst <$> work) law
  | div =>
      have law := rejected_base_source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key setup.source world stop direction ordinal
        owner (.div : RustM (Option Pqxdh.Bytes)) owners environment before ctx held
      simpa only [Functor.map_map, id_map', post,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconPostH, key] using
        congrArg (fun work => Prod.fst <$> work) law
  | ok value =>
      cases value with
      | none =>
          have law := rejected_base_source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key setup.source world stop direction ordinal
            owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before ctx held
          simpa only [Functor.map_map, id_map', post,
            RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconPostH, key] using
            congrArg (fun work => Prod.fst <$> work) law
      | some ready =>
          simp only [post]
          rw [post_bind_run, map_bind]
          let head := (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
            setup.source.crypto key) (simulateQ (evaluateCells setup.source world stop direction ordinal)
              ((((InitialOpening.initialOpening setup.source ready).run owners).run environment).run before))).run ctx
          let next : NativePostState n source P KemSK
              (RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed
                RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) pqxdh.BeaconAborted)) →
              ProbComp (NativePostState n source P KemSK (RustM (Option Pqxdh.Bytes))) := fun actual =>
            simulateQ (CellService.impl setup.source world stop + CellService.coins)
              ((((nativeAfterOpening index owner actual.1.1.1).run actual.1.1.2).run actual.1.2).run actual.2)
          have headSource : projectPost (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome
              (InitialOpening.mapCompleted (projectKernel key))) key <$> head = _ :=
            InitialOpening.initial_opening_source setup wire world stop direction ordinal
              ready owners environment before ctx held localMarkers
          calc
            _ = (projectPost (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome
                (InitialOpening.mapCompleted (projectKernel key))) key <$> head) >>= next := by
              rw [bind_map_left]
              apply OracleComp.bind_congr_of_forall_mem_support
              intro actual supported
              have reached := InitialOpening.initial_opening_prefix key setup.source.crypto setup.source world stop direction ordinal
                ready owners environment before ctx held localMarkers actual supported
              have law := after_opening_source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key setup.source world stop direction ordinal
                index owner actual.1.1.1.1 actual.1.1.1.2 actual.1.1.2 actual.1.2 actual.2 reached.1 reached.2
              simpa only [Functor.map_map, id_map', projectPost, key] using
                congrArg (fun work => Prod.fst <$> work) law
            _ = _ := by
              rw [headSource]
              simp only [next, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconPostH,
                StateT.run_bind, simulateQ_bind, nativeAfterOpening]
              rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.afterOpening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.afterOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.after_opening_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.after_opening_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.after_opening_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.after_opening_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.post_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.post_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.post_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.post_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.afterOpening includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejectedBase,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.installContinuation]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.afterOpening excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.openingCall,
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.post includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initialOpening,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.afterOpening,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejectedBase,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.openingCall]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.post excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.after_opening_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_continuation_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.after_opening_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_continuation_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.post_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initial_opening_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.after_opening_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.post_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initial_opening_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initial_opening_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.after_opening_source,
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.post_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder]
