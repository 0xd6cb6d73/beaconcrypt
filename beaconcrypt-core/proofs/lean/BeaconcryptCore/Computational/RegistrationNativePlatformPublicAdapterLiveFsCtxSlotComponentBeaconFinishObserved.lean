-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconFinishBody
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconRejoin

/-! The actual observed Finish wrapper runs its literal body between the original current-state Get and fresh Get/commit/Put boundaries. Every body result commits its returned owners and metadata over the same reached Word, preserving observations, provider, historical receipts and root cache. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

private noncomputable def observeWord (work : ServiceM n source P KemSK A) :
    StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) A := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$> work.run before.2

private theorem observe_word_run (work : ServiceM n source P KemSK A)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    (observeWord work).run before = (fun result => (result.1, (before.1, result.2))) <$> work.run before.2 := rfl

private noncomputable def observedWork (work : InitialOpening.BeaconM n source P KemSK A) :
    StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) A := do
  let before ← observeWord getNative
  let result ← (work.run before.beacons).run (envPart before.server.world)
  let current ← observeWord getNative
  observeWord (putNative {current with
    beacons := result.1.2
    server := {current.server with world := withEnv current.server.world result.2}})
  pure result.1.1

private theorem observed_work_run (work : InitialOpening.BeaconM n source P KemSK A)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    (observedWork work).run before =
      (fun result => (result.1.1.1, (result.2.1, rejoin result.1.1.2 result.1.2 result.2.2))) <$>
        ((((work.run (maskNative before.2.1.1).beacons).run
          (envPart (maskNative before.2.1.1).server.world)).run
            (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)))) := by
  simp only [observedWork, StateT.run_bind, observe_word_run, StateT.run_map,
    get_native_run, put_native_run, pure_bind, map_pure, bind_pure_comp]
  rfl

/-- The complete actual observed Finish runs the literal client and merges its returned locals over the same freshly reached Native state. -/
noncomputable def observed (rootIndex index : Nat) (packet : Option registration.ResponsePacket) :
    StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) (RustM (Option Pqxdh.Bytes)) :=
  observedWork (body setup selected pairs publicKey challenge exposed rootIndex index packet)

/-- Exact whole observed Finish execution retains the actual body poststate and observations through the original fresh reached-state rejoin. -/
theorem observed_run (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    (observed setup selected pairs publicKey challenge exposed rootIndex index packet).run before =
      (fun result => (result.1.1.1, (result.2.1, rejoin result.1.1.2 result.1.2 result.2.2))) <$>
        (((((body setup selected pairs publicKey challenge exposed rootIndex index packet).run
          (maskNative before.2.1.1).beacons).run (envPart (maskNative before.2.1.1).server.world)).run
            (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)))) :=
  observed_work_run _ before

/-- Every actual observed Finish result preserves the complete combined prefix through the same supported body and original fresh reached-state merge; no detached-marker or body certificate is supplied by the caller. -/
theorem observed_prefix
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before.2)
    (result : ((RustM (Option Pqxdh.Bytes) × (List (Option CellService.Handle) × State n source P KemSK)) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto
        (CellService.keyAt setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells setup.source world stop direction ordinal)
        ((observed setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run ctx)) :
    PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) result.2 result.1.2.2 := by
  rw [observed_run] at supported
  simp only [simulateQ_map, StateT.run_map] at supported
  obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  have started := BuildPreservation.mask_word_prefix _ ctx before.2 held
  have post := body_prefix setup selected pairs publicKey challenge exposed world stop direction ordinal
    rootIndex index packet (maskNative before.2.1.1).beacons (envPart (maskNative before.2.1.1).server.world)
    (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)) ctx started started.2.2.1.2 actual reached
  exact rejoin_prefix _ actual.2 actual.1.1.1.2 actual.1.1.2 actual.1.2.2 post.1 post.2

private theorem initial_env_source (key : CtxKey) (cache : CtxRO.QueryCache)
    (before : Native n source P)
    (localMarkers : Cache.SourceLocal key before.server.world.world.primitive.2 before.server.world.recordRequests) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPartH
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH (projectNative key cache before)).server.world =
      projectEnv key cache (envPart (maskNative before).server.world) := by
  exact congrArg (fun markers => (⟨before.server.world.auxiliary, before.server.world.requests,
    markers, before.server.world.signing⟩ : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH))
      (localMarkers cache).symm

private noncomputable def mergeNative
    (result : ((A × RegistrationNativeBeaconFrontend.State source) ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH) ×
      (List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)) :
    A × (List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :=
  (result.1.1.1, (result.2.1, RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
    result.1.1.2 result.1.2 result.2.2))

/-- Complete observed Finish restores its entire original native marginal, deriving every body marker and reached-prefix fact internally from the same actual supported execution. -/
theorem observed_source (wire : RegistrationNativeWire.Wire)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before.2) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (result.1.1, (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((observed setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishObservedH
          setup selected pairs publicKey challenge exposed wire rootIndex index packet).run
            (before.1, projectState key ctx.2.cache before.2)) := by
  dsimp only
  let key := CellService.keyAt setup.source world (direction, ordinal)
  let started : State n source P KemSK := ((maskNative before.2.1.1, before.2.1.2), before.2.2)
  have startedHeld : PrefixInv key ctx started := BuildPreservation.mask_word_prefix key ctx before.2 held
  let environment := envPart (maskNative before.2.1.1).server.world
  let owners := (maskNative before.2.1.1).beacons
  let raw := (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
    (simulateQ (evaluateCells setup.source world stop direction ordinal)
      ((((body setup selected pairs publicKey challenge exposed rootIndex index packet).run owners).run environment).run
        (before.1, started)))).run ctx
  have law := body_source setup selected pairs publicKey challenge exposed wire world stop direction ordinal
    rootIndex index packet owners environment (before.1, started) ctx startedHeld startedHeld.2.2.1.2
  have transported := congrArg (fun actual => mergeNative <$> actual) law
  rw [observed_run]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  calc
    _ = mergeNative <$> ((fun result =>
        (((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
          (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$> raw) := by
      rw [Functor.map_map]
      rw [← bind_pure_comp, ← bind_pure_comp]
      apply bind_congr_of_forall_mem_support
      intro actual supported
      have post := body_prefix setup selected pairs publicKey challenge exposed world stop direction ordinal
        rootIndex index packet owners environment (before.1, started) ctx startedHeld startedHeld.2.2.1.2 actual supported
      congr 1
      change (actual.1.1.1.1, (actual.1.2.1,
        projectState key actual.2.2.cache (rejoin actual.1.1.1.2 actual.1.1.2 actual.1.2.2))) = _
      rw [rejoin_source key actual.2.2.cache actual.1.1.1.2 actual.1.1.2 actual.1.2.2 post.2]
      rfl
    _ = mergeNative <$> simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishHandlerH
          setup selected pairs publicKey challenge exposed wire rootIndex index packet)
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run owners).run
              (projectEnv key ctx.2.cache environment)).run
                (before.1, projectState key ctx.2.cache started)) := transported
    _ = _ := by
      rw [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishObservedH,
        RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_observed_work_run, simulateQ_map]
      dsimp only [mergeNative, owners, environment, started]
      simp only [projectState, projectWord, mask_native_source]
      rw [initial_env_source (CellService.keyAt setup.source world (direction, ordinal))
        ctx.2.cache before.2.1.1 held.2.2.1.2]
      rfl

/-- One actual complete Finish initializes only its per-call observations, executes the observed client once and returns its original reply and ordered root observations with the complete reached Word. -/
noncomputable def finish (rootIndex index : Nat) (packet : Option registration.ResponsePacket) :
    ServiceM n source P KemSK (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) := fun before =>
  (fun result => ((result.1, result.2.1), result.2.2)) <$>
    (observed setup selected pairs publicKey challenge exposed rootIndex index packet).run ([], before)

/-- The exact complete Finish run retains every reached state and merely returns the per-call observations alongside its reply. -/
theorem finish_run (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK) :
    (finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (observed setup selected pairs publicKey challenge exposed rootIndex index packet).run ([], before) := rfl

/-- Actual complete Finish support retains the full combined prefix, with every intermediate body and marker condition derived internally. -/
theorem finish_prefix
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before)
    (result : (((RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto
        (CellService.keyAt setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells setup.source world stop direction ordinal)
        ((finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run ctx)) :
    PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) result.2 result.1.2 := by
  rw [finish_run] at supported
  simp only [simulateQ_map, StateT.run_map] at supported
  obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact observed_prefix setup selected pairs publicKey challenge exposed world stop direction ordinal
    rootIndex index packet ([], before) ctx held actual reached

/-- The complete actual Finish restores its original reply, ordered root observations and entire native Word marginal without a caller body, marker, selected-freshness or source certificate. -/
theorem finish_source (wire : RegistrationNativeWire.Wire)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishH
          setup selected pairs publicKey challenge exposed wire rootIndex index packet).run
            (projectState key ctx.2.cache before)) := by
  have law := congrArg (fun actual => (fun result => ((result.1, result.2.1), result.2.2)) <$> actual)
    (observed_source setup selected pairs publicKey challenge exposed wire world stop direction ordinal
      rootIndex index packet ([], before) ctx held)
  simp only [Functor.map_map] at law
  rw [finish_run]
  change _ = simulateQ (CellService.impl setup.source world stop + CellService.coins)
    ((fun result => ((result.1, result.2.1), result.2.2)) <$>
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishObservedH
        setup selected pairs publicKey challenge exposed wire rootIndex index packet).run
          ([], projectState (CellService.keyAt setup.source world (direction, ordinal)) ctx.2.cache before))
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map] using law

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.body,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.getNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.putNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.openingCall]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishHandlerH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_run excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluateCells]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.body_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix,
  OracleComp.mem_support_map_peel]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.body_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.body_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin_source,
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_observed_work_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.openingCall]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.observed_source]
