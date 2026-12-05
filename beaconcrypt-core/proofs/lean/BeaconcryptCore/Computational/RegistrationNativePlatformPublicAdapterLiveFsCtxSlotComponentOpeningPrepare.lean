-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentOpeningCell
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconInitialRuns

/-! Original Beacon first-KDF callbacks retain their exact passive pre-call markers and all local/Word states. The source normalizers expose the subsequent actual root-reference cell controller, so opaque execution needs neither the discarded native template material nor a source-key evaluator. Parser admission remains local here and will be supplied by the actual initial parser. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Passive original callback kinds append to the same complete local metadata without reading or changing any runtime state. -/
def markEnv (environment : Env) (calls : List RegistrationWorldAgreement.RecordCall) : Env :=
  {environment with recordRequests := fun key cache => environment.recordRequests key cache ++ calls}

/-- Exact complete local source restoration retains every auxiliary/request/receipt field and the original appended kinds. -/
theorem mark_env_source (key : CtxKey) (cache : CtxRO.QueryCache)
    (environment : Env) (calls : List RegistrationWorldAgreement.RecordCall) :
    projectEnv key cache (markEnv environment calls) =
      {projectEnv key cache environment with recordRequests := (projectEnv key cache environment).recordRequests ++ calls} := rfl

/-- Appending only original passive callback kinds preserves the incoming marker field's dependence on its same actual cache cut. -/
theorem mark_env_local (key : CtxKey) (cut : Cache.Cut) (environment : Env)
    (calls : List RegistrationWorldAgreement.RecordCall)
    (held : Cache.SourceLocal key cut environment.recordRequests) :
    Cache.SourceLocal key cut (markEnv environment calls).recordRequests :=
  Cache.local_post key cut environment.recordRequests (fun _ values => values ++ calls) held

/-- The actual ratchet-KDF pre-marker precedes the same root-reference/one-step cell controller, with no runtime native-template material. -/
noncomputable def kdfOpening {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (context : record.OpenFrameContext) : BeaconM n source P KemSK (RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted)) :=
  fun owners environment before =>
    ((((cellOpening kdf ready context).run owners).run (markEnv environment [.ratchetKdf])).run before)

/-- Actual supported KDF preparation retains the complete combined prefix and detached marker locality with its original pre-call kind. -/
theorem kdf_opening_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id = .ok (.Some context))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted) ×
        RegistrationNativeBeaconFrontend.State source) × Env) ×
        (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((kdfOpening kdf ready context).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests :=
  cell_opening_prefix key crypto kdf world stop direction ordinal ready context admitted owners
    (markEnv environment [.ratchetKdf]) before ctx held
      (mark_env_local key _ environment [.ratchetKdf] localMarkers) result supported

/-- The original native KDF controller and opaque runtime retain the same complete result/Word marginal with exact pre-call marker timing and internally supplied local facts. -/
theorem kdf_opening_source {n : Nat} {source : RegistrationNativeMldsa.Source} {I P KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id = .ok (.Some context))
    (agreement : agreement.BeaconAgreement) (send receive : ratchet.RatchetChain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before.2)
    (localMarkers : Cache.SourceLocal (CellService.keyAt setup.source world (direction, ordinal))
      before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (((RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome
        (mapCompleted (projectKernel key)) result.1.1.1.1, result.1.1.1.2),
      projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((((kdfOpening setup.source ready context).run owners).run environment).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingKdfH setup wire ready
          (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconRecordKdf agreement send receive context)).run
            owners).run (projectEnv key ctx.2.cache environment)).run
              (before.1, projectState key ctx.2.cache before.2)) := by
  dsimp only
  obtain ⟨transcript, native⟩ := RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_kdf_run setup wire
    ready agreement send receive context owners
    (projectEnv (CellService.keyAt setup.source world (direction, ordinal)) ctx.2.cache environment)
    (before.1, projectState (CellService.keyAt setup.source world (direction, ordinal)) ctx.2.cache before.2)
  rw [native]
  let derived := RawCtxInterpretedReceive.decodeResponse
    (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest receive))
  have sourceCell := cell_opening_source setup wire world stop direction ordinal ready context admitted
    agreement send receive derived.1 derived.2 transcript owners (markEnv environment [.ratchetKdf]) before ctx held
      (mark_env_local (CellService.keyAt setup.source world (direction, ordinal)) _ environment [.ratchetKdf] localMarkers)
  simpa only [kdfOpening, StateT.run, mark_env_source, RegistrationWorldAgreement.recordCall] using sourceCell

/-- The literal initial parser retains all Rust/refusal branches and enters the same KDF/cell suffix only on its actual parsed context. -/
noncomputable def initialOpening {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) :
    BeaconM n source P KemSK (RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted)) :=
  fun owners environment before =>
    let marked := markEnv environment [.initialKdf]
    match record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id with
    | .fail error => pure (((.fail error, owners), marked), before)
    | .div => pure (((.div, owners), marked), before)
    | .ok .None => pure (((RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.rejected
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready), owners), marked), before)
    | .ok (.Some context) => ((((kdfOpening kdf ready context).run owners).run marked).run before)

/-- The actual initial parser internally supplies admission to the opening suffix and preserves complete combined prefixes/local marker locality on every branch. -/
theorem initial_opening_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted) ×
        RegistrationNativeBeaconFrontend.State source) × Env) ×
        (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((initialOpening kdf ready).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  have marked := mark_env_local key before.2.1.1.server.world.world.primitive.2 environment [.initialKdf] localMarkers
  simp only [initialOpening, StateT.run] at supported
  cases parsed : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
    ready.candidate.server_binding.identity_key_id with
  | fail error =>
      simp only [parsed, simulateQ_pure] at supported
      obtain rfl := OracleComp.eq_of_mem_support_pure _ supported
      exact ⟨held, marked⟩
  | div =>
      simp only [parsed, simulateQ_pure] at supported
      obtain rfl := OracleComp.eq_of_mem_support_pure _ supported
      exact ⟨held, marked⟩
  | ok value =>
      cases value with
      | none =>
          simp only [parsed, simulateQ_pure] at supported
          obtain rfl := OracleComp.eq_of_mem_support_pure _ supported
          exact ⟨held, marked⟩
      | some context =>
          simp only [parsed] at supported
          exact kdf_opening_prefix key crypto kdf world stop direction ordinal ready context parsed owners
            (markEnv environment [.initialKdf]) before ctx held marked result supported

/-- The actual initial parser supplies every admitted payload fact internally, restoring the entire original native result/Word marginal on all parser and callback branches. -/
theorem initial_opening_source {n : Nat} {source : RegistrationNativeMldsa.Source} {I P KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before.2)
    (localMarkers : Cache.SourceLocal (CellService.keyAt setup.source world (direction, ordinal))
      before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (((RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome
        (mapCompleted (projectKernel key)) result.1.1.1.1, result.1.1.1.2),
      projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((((initialOpening setup.source ready).run owners).run environment).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingInitialH setup wire ready).run
          owners).run (projectEnv key ctx.2.cache environment)).run
            (before.1, projectState key ctx.2.cache before.2)) := by
  dsimp only
  obtain ⟨send, receive, native⟩ := RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_initial_run
    setup wire ready owners (projectEnv (CellService.keyAt setup.source world (direction, ordinal)) ctx.2.cache environment)
      (before.1, projectState (CellService.keyAt setup.source world (direction, ordinal)) ctx.2.cache before.2)
  rw [native]
  clear native
  simp only [initialOpening, StateT.run, RegistrationWorldAgreement.recordCall]
  cases parsed : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
    ready.candidate.server_binding.identity_key_id with
  | fail error =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.continueOpenH, simulateQ_pure]; rfl
  | div =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.continueOpenH, simulateQ_pure]; rfl
  | ok value =>
      cases value with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.continueOpenH, simulateQ_pure]; rfl
      | some context =>
          simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.continueOpenH]
          have actual := kdf_opening_source setup wire world stop direction ordinal ready context parsed
            (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready) send receive owners
            (markEnv environment [.initialKdf]) before ctx held
              (mark_env_local (CellService.keyAt setup.source world (direction, ordinal)) _ environment [.initialKdf] localMarkers)
          simpa only [mark_env_source, StateT.run] using actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.markEnv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.markEnv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.mark_env_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.mark_env_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.mark_env_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.mark_env_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.kdfOpening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.kdfOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.kdf_opening_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.kdf_opening_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.kdf_opening_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.kdf_opening_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initialOpening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initialOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initial_opening_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initial_opening_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initial_opening_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initial_opening_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.mark_env_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectEnv]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.mark_env_local includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_post]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.kdfOpening includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cellOpening,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.markEnv]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.kdf_opening_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cell_opening_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.mark_env_local]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.kdf_opening_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_kdf_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cell_opening_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initialOpening includes [
  beaconcrypt_core.record.OpenFrameContext.from_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.kdfOpening,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.markEnv]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initialOpening excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initial_opening_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.kdf_opening_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.mark_env_local]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initial_opening_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_initial_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.kdf_opening_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.initial_opening_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.mark_env_local]
