-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconFinishHandler

/-! The literal complete Finish client uses the actual preparation, agreement and first-record opening callbacks. Its body returns the full changing local/observed state for the original fresh reached-state commit; native marginal source and actual combined-prefix preservation remain separate statements. -/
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

/-- The complete original Finish client is interpreted literally with the actual component callbacks and fixed first-record opening route. -/
noncomputable def body (rootIndex index : Nat) (packet : Option registration.ResponsePacket) :
    InitialOpening.BeaconM n source P KemSK (RustM (Option Pqxdh.Bytes)) :=
  simulateQ (finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client

/-- The actual complete Finish body restores every original native local/observed Word field; final CTX is erased only in this explicitly marginal source equation. -/
theorem body_source (wire : RegistrationNativeWire.Wire)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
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
          ((((body setup selected pairs publicKey challenge exposed rootIndex index packet).run owners).run
            environment).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishHandlerH
          setup selected pairs publicKey challenge exposed wire rootIndex index packet)
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run owners).run
              (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) :=
  finish_program_source setup selected pairs publicKey challenge exposed wire world stop direction ordinal
    rootIndex index packet RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
    owners environment before ctx held localMarkers

/-- Every actual complete Finish body result retains the full changing combined state and derives its reached prefix and detached marker locality internally. -/
theorem body_prefix
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before.2)
    (localMarkers : Cache.SourceLocal (CellService.keyAt setup.source world (direction, ordinal))
      before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto
        (CellService.keyAt setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells setup.source world stop direction ordinal)
        ((((body setup selected pairs publicKey challenge exposed rootIndex index packet).run owners).run
          environment).run before))).run ctx)) :
    PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) result.2 result.1.2.2 ∧
      Cache.SourceLocal (CellService.keyAt setup.source world (direction, ordinal))
        result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests :=
  finish_program_prefix setup selected pairs publicKey challenge exposed world stop direction ordinal
    rootIndex index packet RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
    owners environment before ctx held localMarkers result supported

/-- The returned local owners/environment commit over the actual reached Word, with precisely the original post-body current masks and no history/provider/root-cache overwrite. -/
def rejoin (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : State n source P KemSK) : State n source P KemSK :=
  let current := maskNative before.1.1
  let committed := {current with
    beacons := owners
    server := {current.server with world := withEnv current.server.world environment}}
  ((maskNative committed, before.1.2), before.2)

private def nativeRejoin (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let current := RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1
  let committed := {current with
    beacons := owners
    server := {current.server with world := RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withEnvH current.server.world environment}}
  ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH committed, before.1.2), before.2)

private theorem env_local_projection (key : CtxKey) (cache : CtxRO.QueryCache) (cut : Cache.Cut)
    (environment : Env) (localMarkers : Cache.SourceLocal key cut environment.recordRequests) :
    projectEnv key (Cache.restrict key cut cache) environment = projectEnv key cache environment := by
  exact congrArg (fun markers => (⟨environment.auxiliary, environment.requests, markers, environment.receipts⟩ :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH)) (localMarkers cache).symm

private theorem native_commit_source (key : CtxKey) (cache : CtxRO.QueryCache)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env) (before : Native n source P)
    (localMarkers : Cache.SourceLocal key before.server.world.world.primitive.2 environment.recordRequests) :
    projectNative key cache {before with
      beacons := owners
      server := {before.server with world := withEnv before.server.world environment}} =
      {projectNative key cache before with
        beacons := owners
        server := {(projectNative key cache before).server with world :=
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withEnvH (projectNative key cache before).server.world (projectEnv key cache environment)}} := by
  simp only [projectNative, with_env_source]
  rw [env_local_projection key cache before.server.world.world.primitive.2 environment localMarkers]

/-- Source restoration commutes with the actual pure reached-state rejoin, using only the detached markers' dependence on their own reached cut. -/
theorem rejoin_source (key : CtxKey) (cache : CtxRO.QueryCache)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : State n source P KemSK)
    (localMarkers : Cache.SourceLocal key before.1.1.server.world.world.primitive.2 environment.recordRequests) :
    projectState key cache (rejoin owners environment before) =
      nativeRejoin owners (projectEnv key cache environment) (projectState key cache before) := by
  simp only [rejoin, nativeRejoin, projectState, projectWord]
  rw [mask_native_source, native_commit_source key cache owners environment (maskNative before.1.1) localMarkers,
    mask_native_source]

/-- The pure actual reached-state rejoin preserves every prefix field, using the reached body's detached marker locality rather than a caller poststate or body-source equality. -/
theorem rejoin_prefix (key : CtxKey) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : State n source P KemSK) (held : PrefixInv key ctx before)
    (localMarkers : Cache.SourceLocal key before.1.1.server.world.world.primitive.2 environment.recordRequests) :
    PrefixInv key ctx (rejoin owners environment before) := by
  let current : State n source P KemSK := ((maskNative before.1.1, before.1.2), before.2)
  have currentHeld : PrefixInv key ctx current := BuildPreservation.mask_word_prefix key ctx before held
  let committed : State n source P KemSK :=
    (({current.1.1 with
      beacons := owners
      server := {current.1.1.server with world := withEnv current.1.1.server.world environment}}, current.1.2), current.2)
  have committedHeld : PrefixInv key ctx committed :=
    ⟨currentHeld.1, currentHeld.2.1, ⟨currentHeld.2.2.1.1, localMarkers⟩, currentHeld.2.2.2⟩
  exact BuildPreservation.mask_word_prefix key ctx committed committedHeld

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.body

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.body_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.body_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.body_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.body_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.body includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finishHandler,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.openingCall]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.body excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishHandlerH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.body_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.body_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_program_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withEnv]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluateCells,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.mask_native_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]
