-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconKernel

/-! Ordinary Beacon agreement appends its original public request journal before the saved-owner primitive, retaining both detached local layers, observations and the complete reached Word/CTX. Root interception remains a distinct actual root-presence callback. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

private noncomputable def observeAgreement {A : Type} (work : ServiceM n source P KemSK A) :
    StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) A := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$> work.run before.2

/-- Ordinary agreement records the original public request first, then runs the same saved-owner primitive with the complete local and persistent state. -/
noncomputable def beaconOld :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (InitialOpening.BeaconM n source P KemSK) := fun query => do
  agreementJournal query
  beaconBase (observeAgreement (simulateQ
    (beaconKernel setup selected pairs publicKey challenge exposed owner oneTime)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)))

private theorem old_run
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((beaconOld setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run environment).run before) =
      (fun result => (((result.1, owners),
        {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}),
          (before.1, result.2))) <$>
        (simulateQ (beaconKernel setup selected pairs publicKey challenge exposed owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run before.2 := by
  simp only [beaconOld, agreementJournal, StateT.run_bind,
    StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind]
  simp only [beaconBase, observeAgreement, StateT.run, Functor.map_map]

private theorem native_old_run
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH)
    (before : List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconOldH
      setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run environment).run before) =
      (fun result => (((result.1, owners),
        {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}),
          (before.1, result.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconKernelH
          setup selected pairs publicKey challenge exposed owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run before.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconOldH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconBaseH,
    StateT.run_bind, StateT.run_lift, StateT.run_modify, map_pure, pure_bind,
    bind_pure_comp, StateT.run_map, Functor.map_map]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.liftObservedH,
    StateT.run, Functor.map_map]

/-- Ordinary agreement restores both local layers, observations, complete original Word and unchanged CTX through the same entered primitive computation. -/
theorem beacon_old_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2) :
    (fun result => ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((beaconOld setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconOldH
            setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run
              (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  have law := beacon_kernel_program_source setup selected pairs publicKey challenge exposed owner oneTime
    decode ctxCrypto key crypto world stop direction ordinal
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query) before.2 ctx held
  have mapped := congrArg (fun work => (fun result =>
    ((((result.1.1, owners), projectEnv key result.2.2.cache
      {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}),
        (before.1, result.1.2)), result.2)) <$> work) law
  simpa only [old_run, native_old_run, simulateQ_map, StateT.run_map, Functor.map_map, projectEnv] using mapped

/-- The same actual ordinary callback result supplies complete prefix preservation and detached marker locality internally. -/
theorem beacon_old_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((beaconOld setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  rw [old_run] at supported
  simp only [simulateQ_map, StateT.run_map, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  have post := beacon_kernel_program_prefix setup selected pairs publicKey challenge exposed owner oneTime
    decode ctxCrypto key crypto world stop direction ordinal
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query) before.2 ctx held raw reached
  refine ⟨post.1, ?_⟩
  change Cache.SourceLocal key raw.1.2.1.1.server.world.world.primitive.2 environment.recordRequests
  rw [post.2.2]
  exact localMarkers

/-- Actual root interception and ordinary agreement retain their distinct original callbacks and the same saved owner and root index. -/
noncomputable def beaconDriver (rootIndex : Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (InitialOpening.BeaconM n source P KemSK)
  | .inl query => beaconRoot setup.hmac rootIndex query
  | .inr query => beaconOld setup selected pairs publicKey challenge exposed owner oneTime query

/-- Each actual root or ordinary driver query restores the complete native local/observed Word and unchanged CTX; no whole-method source or frame certificate is supplied. -/
theorem beacon_driver_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2) :
    (fun result => ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex query).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconDriverH
            setup selected pairs publicKey challenge exposed owner oneTime rootIndex query).run owners).run
              (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  rcases query with query | query
  · exact beacon_root_source decode ctxCrypto key crypto world stop direction ordinal
      setup.hmac rootIndex query owners environment before ctx
  · exact beacon_old_source setup selected pairs publicKey challenge exposed owner oneTime
      decode ctxCrypto key crypto world stop direction ordinal query owners environment before ctx held

/-- Every actual root or ordinary driver result supplies its full reached prefix and detached record-marker locality internally. -/
theorem beacon_driver_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex query).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  rcases query with query | query
  · exact beacon_root_prefix decode ctxCrypto key crypto world stop direction ordinal
      setup.hmac rootIndex query owners environment before ctx held localMarkers result supported
  · exact beacon_old_prefix setup selected pairs publicKey challenge exposed owner oneTime
      decode ctxCrypto key crypto world stop direction ordinal query owners environment before ctx held localMarkers result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconOld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconOld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_old_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_old_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_old_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_old_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconDriver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconDriver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconOld includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreementJournal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconOld excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconOldH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_old_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_old_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_kernel_program_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconDriver includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconRoot,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconOld]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_root_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_old_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_root_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_old_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconDriver excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconDriverH]
