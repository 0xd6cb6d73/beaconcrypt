-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlSharedCache
/-! The actual opaque hash callback stores its own returned digest at the exact queried CTX transcript. Forward coin-certified World transport retains every reached state under any fixed cell World and stop. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleFrames (nativeWorld)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The literal actual World hash stores its same returned digest and extends the shared cache under every cell World and stop. -/
theorem world_hash_shared_receipt
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (bytes : Pqxdh.Bytes) (before : WorldH n) (result : CtxRomAuth.CtxDigest × WorldH n)
    (supported : result ∈ support (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((effectsH (.inr (.hash bytes))).run before))) :
    before.primitive.2 ≤ result.2.primitive.2 ∧ result.2.primitive.2 ((), bytes) = some result.1 := by
  have same : simulateQ (CellService.impl crypto world stop + CellService.coins) ((effectsH (.inr (.hash bytes))).run before) =
      simulateQ (CellService.worldZero crypto root) ((effectsH (.inr (.hash bytes))).run before) :=
    onlyCoins_interpret _ (effects_only _ before) _ _ _
  have mapped : (result.1, nativeWorld crypto root result.2) ∈ support
      ((PqxdhRecordLiftWorld.effects (.inr (.hash bytes))).run (nativeWorld crypto root before)) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.effects_source crypto root _ before,
      ← same, support_map]
    exact ⟨result, supported, rfl⟩
  have projected : (result.1, ((), result.2.primitive.2)) ∈ support
      ((fun actual => (actual.1, ((), actual.2))) <$>
        (CtxRomAuth.ctxRandomOracle ((), bytes)).run before.primitive.2) := by
    have nativeMapped : (result.1, RegistrationWorldAuthentication.project (nativeWorld crypto root result.2)) ∈ support
        (Prod.map id RegistrationWorldAuthentication.project <$>
          (PqxdhRecordLiftWorld.effects (.inr (.hash bytes))).run (nativeWorld crypto root before)) := by
      rw [support_map]
      exact ⟨(result.1, nativeWorld crypto root result.2), mapped, rfl⟩
    rw [RegistrationWorldAuthentication.hash_project] at nativeMapped
    exact nativeMapped
  obtain ⟨actual, called, returned⟩ := OracleComp.mem_support_map_peel _ _ projected
  have cached := MldsaSharedAuthentication.query_cached bytes before.primitive.2 actual called
  have digest := congrArg Prod.fst returned
  have cache := congrArg (fun value => value.2.2) returned
  change result.1 = actual.1 at digest
  change result.2.primitive.2 = actual.2 at cache
  rw [digest, cache]
  exact cached

/-- The actual full H World-hash lift retains its own digest and all native/provider/root/platform poststates. -/
theorem native_hash_shared_receipt
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (bytes : Pqxdh.Bytes) (before : StateH n source P KemSK) (result : CtxRomAuth.CtxDigest × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((worldWorkH (effectsH (.inr (.hash bytes)))).run before))) :
    sharedCacheH before ≤ sharedCacheH result.2 ∧ sharedCacheH result.2 ((), bytes) = some result.1 := by
  simp only [worldWorkH, nativeWorkH, StateT.run, Functor.map_map, simulateQ_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact world_hash_shared_receipt crypto root world stop bytes before.1.1.server.world.world actual member

/-- The real post-hash uniform mask retains the same returned digest and its reached shared-cache lookup. -/
theorem finished_hash_shared_receipt
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (bytes : Pqxdh.Bytes) (before : StateH n source P KemSK) (result : CtxRomAuth.CtxDigest × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((finishNativeH (worldWorkH (effectsH (.inr (.hash bytes))))).run before))) :
    sharedCacheH before ≤ sharedCacheH result.2 ∧ sharedCacheH result.2 ((), bytes) = some result.1 := by
  simp only [finishNativeH, StateT.run, simulateQ_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact native_hash_shared_receipt crypto root world stop bytes before actual member

/-- The observed hash lift keeps the same per-call observations, actual digest and full reached-state cache. -/
theorem observed_hash_shared_receipt
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (bytes : Pqxdh.Bytes) (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : CtxRomAuth.CtxDigest × (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((liftObservedH (finishNativeH (worldWorkH (effectsH (.inr (.hash bytes)))))).run before))) :
    sharedCacheH before.2 ≤ sharedCacheH result.2.2 ∧ sharedCacheH result.2.2 ((), bytes) = some result.1 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run, simulateQ_map] at supported
  obtain ⟨actual, member, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact finished_hash_shared_receipt crypto root world stop bytes before.2 actual member

/-- The literal Beacon commitment hash enters its original marker, executes one actual World hash and retains its same owners/environment/observations/full H result. -/
theorem beacon_hash_raw_run {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (transcript : commitment.CommitmentTranscript)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    ((((beaconRecordsH setup wire (.hash transcript)).run owners).run environment).run before) =
      (fun actual : CtxRomAuth.CtxDigest × (List (Option CellService.Handle) × StateH n source P KemSK) =>
        (((.Some (RegistrationAuthenticationShared.digestArray actual.1), owners),
          {environment with recordRequests := environment.recordRequests ++
            [RegistrationWorldAgreement.recordCall (.hash transcript)]}), actual.2)) <$>
        ((liftObservedH (finishNativeH (worldWorkH
          (effectsH (.inr (.hash (PqxdhRefinement.absBytes transcript.bytes))))))).run before) := by
  unfold beaconRecordsH frontendObservedH
  simp only [StateT.run]
  change ((simulateQ (fun query => liftObservedH (finishNativeH (worldWorkH (effectsH query))))
    ((fun digest : CtxRomAuth.CtxDigest => ((core.option.Option.Some (RegistrationAuthenticationShared.digestArray digest), owners),
      {environment with recordRequests := environment.recordRequests ++
        [RegistrationWorldAgreement.recordCall (.hash transcript)]})) <$>
      liftM ((PqxdhRecordLiftInterface.EnvEffects n).query
        (.inr (.hash (PqxdhRefinement.absBytes transcript.bytes)))))).run before) = _
  rw [simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rfl

/-- Every supported literal Beacon commitment hash returns its own typed digest at the same reached shared cache and exact original transcript. -/
theorem beacon_hash_shared_receipt {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (root : PqxdhSecretInputKdf.RootOutput) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (transcript : commitment.CommitmentTranscript)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((core.option.Option RegistrationAuthenticationFlow.Digest × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((((beaconRecordsH setup wire (.hash transcript)).run owners).run environment).run before))) :
    ∃ digest, result.1.1.1 = .Some (RegistrationAuthenticationShared.digestArray digest) ∧
      sharedCacheH before.2 ≤ sharedCacheH result.2.2 ∧
      sharedCacheH result.2.2 ((), PqxdhRefinement.absBytes transcript.bytes) = some digest := by
  rw [beacon_hash_raw_run, simulateQ_map] at supported
  obtain ⟨actual, member, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact ⟨actual.1, rfl, observed_hash_shared_receipt setup.source root world stop
    (PqxdhRefinement.absBytes transcript.bytes) before actual member⟩

/-- A prior receipt for this exact transcript forces the actual Beacon hash to return that same digest, while retaining all real reached effects. -/
theorem beacon_hash_cached_reply {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (root : PqxdhSecretInputKdf.RootOutput) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (transcript : commitment.CommitmentTranscript)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((core.option.Option RegistrationAuthenticationFlow.Digest × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (digest : CtxRomAuth.CtxDigest)
    (cached : sharedCacheH before.2 ((), PqxdhRefinement.absBytes transcript.bytes) = some digest)
    (supported : result ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((((beaconRecordsH setup wire (.hash transcript)).run owners).run environment).run before))) :
    result.1.1.1 = .Some (RegistrationAuthenticationShared.digestArray digest) := by
  obtain ⟨actual, returned, growth, lookup⟩ := beacon_hash_shared_receipt setup wire root world stop
    transcript owners environment before result supported
  have same : actual = digest := Option.some.inj (lookup.symm.trans (growth cached))
  simpa only [same] using returned

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_hash_shared_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_hash_shared_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_hash_shared_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_hash_shared_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finished_hash_shared_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finished_hash_shared_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_hash_shared_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_hash_shared_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_hash_raw_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_hash_raw_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_hash_shared_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_hash_shared_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_hash_cached_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_hash_cached_reply
