-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconPreparation

/-! Whole Finish preparation selects the actual stored owner and preserves every missing-owner, phase, aborted-state and response result. The source join uses the same supported authentication result and its reached prefix; no independent-marginal or caller whole-method certificate is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

/-- The actual authentication result chooses the continuation at its reached local and persistent state. -/
noncomputable def prepareActive (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    InitialOpening.BeaconM n source P KemSK (Prepared source) := do
  let reply ← prepareAuthentication setup index pending aborted packet
  prepareChoice index owner oneTime reply

private theorem active_bind_run {A B : Type}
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

/-- The full actual authentication/choice bind preserves every supported prefix and detached marker at the same reached state. -/
theorem prepare_active_prefix (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((prepareActive setup index owner oneTime pending aborted packet).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  rw [prepareActive, active_bind_run] at supported
  obtain ⟨head, headSupport, tailSupport⟩ := OracleComp.mem_support_bind_peel _ _ supported
  have reached := prepare_authentication_prefix setup decode ctxCrypto key crypto world stop direction ordinal
    index pending aborted packet owners environment before ctx held localMarkers head headSupport
  exact prepare_choice_prefix decode ctxCrypto key crypto world stop direction ordinal index owner oneTime
    head.1.1.1.1 head.1.1.1.2 head.1.1.2 head.1.2 head.2 reached.1 reached.2 result tailSupport

private abbrev NativePreparedState (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK A : Type) :=
  ((A × RegistrationNativeBeaconFrontend.State source) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH) ×
    (List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)

private def projectPrepared {A : Type} (key : CtxKey)
    (result : (((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) :
    NativePreparedState n source P KemSK A :=
  (((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
    (result.1.2.1, projectState key result.2.2.cache result.1.2.2))

/-- Active preparation restores the complete original native marginal using the same supported authentication head and its internally derived reached prefix. -/
theorem prepare_active_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    (fun result => (((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((prepareActive setup index owner oneTime pending aborted packet).run owners).run environment).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareActiveH setup index owner oneTime pending aborted packet).run
          owners).run (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  rw [prepareActive, active_bind_run, map_bind]
  let head := (simulateQ (Component.source decode ctxCrypto key)
    (simulateQ (evaluateCells crypto world stop direction ordinal)
      ((((prepareAuthentication setup index pending aborted packet).run owners).run environment).run before))).run ctx
  let next : NativePreparedState n source P KemSK (RustM RegistrationResponseExecutor.ResponseResult) →
      ProbComp (NativePreparedState n source P KemSK (Prepared source)) := fun actual =>
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareChoiceH index owner oneTime actual.1.1.1).run
        actual.1.1.2).run actual.1.2).run actual.2)
  have headSource : projectPrepared key <$> head = _ :=
    prepare_authentication_source setup decode ctxCrypto key crypto world stop direction ordinal
      index pending aborted packet owners environment before ctx held localMarkers
  calc
    _ = (projectPrepared key <$> head) >>= next := by
      rw [bind_map_left]
      apply OracleComp.bind_congr_of_forall_mem_support
      intro actual supported
      have reached := prepare_authentication_prefix setup decode ctxCrypto key crypto world stop direction ordinal
        index pending aborted packet owners environment before ctx held localMarkers actual supported
      have law := prepare_choice_source decode ctxCrypto key crypto world stop direction ordinal index owner oneTime
        actual.1.1.1.1 actual.1.1.1.2 actual.1.1.2 actual.1.2 actual.2 reached.1
      simpa only [Functor.map_map, id_map', projectPrepared] using congrArg (fun work => Prod.fst <$> work) law
    _ = _ := by
      rw [headSource]
      simp only [next, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareActiveH,
        StateT.run_bind, simulateQ_bind]

/-- Whole preparation reads the actual local owner and preserves every absent, wrong-phase and aborted-state failure branch. -/
noncomputable def prepare (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    InitialOpening.BeaconM n source P KemSK (Prepared source) := do
  let owners ← get
  match owners[index]? with
  | none => pure (.finished (.ok none))
  | some owner => match owner.phase with
    | .initSent pending oneTime => match pending.aborted_state with
      | .fail error => pure (.finished (.fail error))
      | .div => pure (.finished .div)
      | .ok aborted => prepareActive setup index owner oneTime pending aborted packet
    | _ => pure (.finished (.ok none))

private theorem prepare_run (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((prepare setup index packet).run owners).run environment).run before) =
      (match owners[index]? with
      | none => pure (((Prepared.finished (.ok none), owners), environment), before)
      | some owner => match owner.phase with
        | .initSent pending oneTime => match pending.aborted_state with
          | .fail error => pure (((Prepared.finished (.fail error), owners), environment), before)
          | .div => pure (((Prepared.finished .div, owners), environment), before)
          | .ok aborted => ((((prepareActive setup index owner oneTime pending aborted packet).run owners).run environment).run before)
        | _ => pure (((Prepared.finished (.ok none), owners), environment), before)) := by
  simp only [prepare, StateT.run_bind, StateT.run_get, pure_bind]
  cases selected : owners[index]? with
  | none => rfl
  | some owner =>
      cases phase : owner.phase with
      | initSent pending oneTime =>
          cases aborted : pending.aborted_state <;> simp only [phase, aborted] <;> rfl
      | fresh => simp only [phase]; rfl
      | freshWithCoins oneTime => simp only [phase]; rfl
      | established completed => simp only [phase]; rfl
      | aborted control => simp only [phase]; rfl

/-- Every actual whole-preparation branch preserves the complete supported prefix and detached marker locality internally. -/
theorem prepare_prefix (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((prepare setup index packet).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  rw [prepare_run] at supported
  cases selected : owners[index]? with
  | none =>
      simp only [selected, StateT.run] at supported
      subst result
      exact ⟨held, localMarkers⟩
  | some owner =>
      cases phase : owner.phase with
      | initSent pending oneTime =>
          cases aborted : pending.aborted_state with
          | fail error =>
              simp only [selected, phase, aborted, StateT.run] at supported
              subst result
              exact ⟨held, localMarkers⟩
          | div =>
              simp only [selected, phase, aborted, StateT.run] at supported
              subst result
              exact ⟨held, localMarkers⟩
          | ok abortedState =>
              simp only [selected, phase, aborted] at supported
              exact prepare_active_prefix setup decode ctxCrypto key crypto world stop direction ordinal
                index owner oneTime pending abortedState packet owners environment before ctx held localMarkers result supported
      | fresh =>
          simp only [selected, phase, StateT.run] at supported
          subst result
          exact ⟨held, localMarkers⟩
      | freshWithCoins oneTime =>
          simp only [selected, phase, StateT.run] at supported
          subst result
          exact ⟨held, localMarkers⟩
      | established completed =>
          simp only [selected, phase, StateT.run] at supported
          subst result
          exact ⟨held, localMarkers⟩
      | aborted control =>
          simp only [selected, phase, StateT.run] at supported
          subst result
          exact ⟨held, localMarkers⟩

/-- Whole preparation restores the complete original native marginal for every actual owner/phase/Rust branch, deriving all continuation conditions internally. -/
theorem prepare_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    (fun result => (((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((prepare setup index packet).run owners).run environment).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareFinishH setup index packet).run owners).run
          (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  rw [prepare_run]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareFinishH,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases selected : owners[index]? with
  | none => rfl
  | some owner =>
      cases phase : owner.phase with
      | initSent pending oneTime =>
          cases aborted : pending.aborted_state with
          | fail error => simp only [phase, aborted]; rfl
          | div => simp only [phase, aborted]; rfl
          | ok abortedState =>
              simp only [phase, aborted]
              exact prepare_active_source setup decode ctxCrypto key crypto world stop direction ordinal
                index owner oneTime pending abortedState packet owners environment before ctx held localMarkers
      | fresh => simp only [phase]; rfl
      | freshWithCoins oneTime => simp only [phase]; rfl
      | established completed => simp only [phase]; rfl
      | aborted control => simp only [phase]; rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareActive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareActive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_active_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_active_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_active_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_active_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareActive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareAuthentication,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareChoice]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareActive excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareActiveH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepareActive]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareFinishH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_active_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_authentication_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_authentication_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_choice_source,
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_active_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_authentication_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_choice_prefix,
  OracleComp.mem_support_bind_peel]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_active_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_active_prefix]
