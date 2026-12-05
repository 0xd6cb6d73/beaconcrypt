-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOpeningFrame
/-! Actual opaque World effects retain the shared CTX cache under every fixed cell interpretation. Only the already proved coin-only callback syntax is transported to the original full World effect; no whole source-success inverse is used. Masks and fresh reached-state joins preserve this same cache. -/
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

/-- This is the literal current shared CTX cache in the complete opaque H state. -/
def sharedCacheH (before : StateH n source P KemSK) : CtxRomAuth.CtxRO.QueryCache :=
  before.1.1.server.world.world.primitive.2

/-- The original current uniform mask keeps all prior CTX receipts. -/
theorem shared_cache_mask (before : StateH n source P KemSK) :
    sharedCacheH ((maskNativeH before.1.1, before.1.2), before.2) = sharedCacheH before := rfl

/-- Fresh Beacon-local publication keeps the cache reached by the actual callback body. -/
theorem shared_cache_rejoin (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : StateH n source P KemSK) :
    sharedCacheH (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH owners environment before) =
      sharedCacheH before := rfl

/-- Every actual World effect extends the same CTX cache under any World/stop; the coin-only certificate is supplied internally for this literal callback. -/
theorem world_effect_shared_cache
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) (before : WorldH n)
    (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × WorldH n)
    (supported : result ∈ support (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((effectsH query).run before))) :
    before.primitive.2 ≤ result.2.primitive.2 := by
  have same : simulateQ (CellService.impl crypto world stop + CellService.coins) ((effectsH query).run before) =
      simulateQ (CellService.worldZero crypto root) ((effectsH query).run before) :=
    onlyCoins_interpret _ (effects_only query before) _ _ _
  have mapped : (result.1, nativeWorld crypto root result.2) ∈ support
      ((PqxdhRecordLiftWorld.effects query).run (nativeWorld crypto root before)) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.effects_source crypto root query before,
      ← same, support_map]
    exact ⟨result, supported, rfl⟩
  exact RegistrationWorldCache.effects_cache query (nativeWorld crypto root before)
    (result.1, nativeWorld crypto root result.2) mapped

/-- Lifting the real World effect into the full opaque native/provider/root/platform state preserves its cache extension and every other reached coordinate. -/
theorem native_world_effect_shared_cache
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) (before : StateH n source P KemSK)
    (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((worldWorkH (effectsH query)).run before))) :
    sharedCacheH before ≤ sharedCacheH result.2 := by
  simp only [worldWorkH, nativeWorkH, StateT.run, Functor.map_map, simulateQ_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact world_effect_shared_cache crypto root world stop query before.1.1.server.world.world actual member

/-- The actual post-body mask retains the cache reached by a supported body; the local helper condition concerns that same complete body result. -/
theorem finish_native_shared_cache {Value : Type}
    (service : QueryImpl CellSpec ProbComp)
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (frame : ∀ actual ∈ support (simulateQ service (work.run before)), sharedCacheH before ≤ sharedCacheH actual.2)
    (supported : result ∈ support (simulateQ service ((finishNativeH work).run before))) :
    sharedCacheH before ≤ sharedCacheH result.2 := by
  simp only [finishNativeH, StateT.run, simulateQ_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact frame actual member

/-- Each literal masked World callback internally supplies the full cache-extension law under any fixed World and stop. -/
theorem finished_world_effect_shared_cache
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) (before : StateH n source P KemSK)
    (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((finishNativeH (worldWorkH (effectsH query))).run before))) :
    sharedCacheH before ≤ sharedCacheH result.2 :=
  finish_native_shared_cache _ _ before result
    (fun actual member => native_world_effect_shared_cache crypto root world stop query before actual member) supported

/-- The actual observed World leaf retains its observation list and complete body state while extending the shared cache. -/
theorem observed_world_effect_shared_cache
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((liftObservedH (finishNativeH (worldWorkH (effectsH query)))).run before))) :
    sharedCacheH before.2 ≤ sharedCacheH result.2.2 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run, simulateQ_map] at supported
  obtain ⟨actual, member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  have retained := finished_world_effect_shared_cache crypto root world stop query before.2 actual member
  exact (congrArg (fun value => sharedCacheH value.2.2) same) ▸ retained

private theorem observed_program_shared_cache {J Value : Type} {spec : OracleSpec J}
    (service : QueryImpl CellSpec ProbComp)
    (handler : QueryImpl spec (OM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (steps : ∀ query before actual, actual ∈ support (simulateQ service ((handler query).run before)) →
      sharedCacheH before.2 ≤ sharedCacheH actual.2.2)
    (work : OracleComp spec Value) (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : Value × (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ service ((simulateQ handler work).run before))) :
    sharedCacheH before.2 ≤ sharedCacheH result.2.2 := by
  rw [QueryImpl.simulateQ_mapStateTBase_run] at supported
  exact simulateQ_run_preservesInv (service.mapStateTBase handler)
    (fun after => sharedCacheH before.2 ≤ sharedCacheH after.2)
    (fun query current earlier actual member => earlier.trans (steps query current actual member))
    work before (le_refl _) result supported

/-- The original restricted World frontend preserves the cache through its actual local owners/environment run and every reached World effect under any fixed cell World. -/
theorem frontend_shared_cache {Value : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((Value × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((((frontendObservedH work quiet).run owners).run environment).run before))) :
    sharedCacheH before.2 ≤ sharedCacheH result.2.2 := by
  change result ∈ support (simulateQ (CellService.impl crypto world stop + CellService.coins)
    ((simulateQ (fun query => liftObservedH (finishNativeH (worldWorkH (effectsH query))))
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict
        ((work.run owners).run environment) (quiet owners environment))).run before)) at supported
  exact observed_program_shared_cache _ _
    (fun query current actual member => observed_world_effect_shared_cache crypto root world stop query current actual member)
    _ before result supported

/-- Every actual Beacon record callback supplies its original restricted-source certificate internally, including its true hash cache and optional primitive outcomes. -/
theorem beacon_record_shared_cache {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (root : PqxdhSecretInputKdf.RootOutput) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (query : RegistrationRecordPrimitives.Request)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((RegistrationRecordPrimitives.Spec.Range query × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((((beaconRecordsH setup wire query).run owners).run environment).run before))) :
    sharedCacheH before.2 ≤ sharedCacheH result.2.2 :=
  frontend_shared_cache setup.source root world stop _ _ owners environment before result supported

/-- Any adaptive actual record continuation preserves all prior shared CTX receipts through its genuine local and persistent reached states, including every Rust/optional branch. -/
theorem beacon_record_program_shared_cache {I Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (root : PqxdhSecretInputKdf.RootOutput) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (work : OracleComp RegistrationRecordPrimitives.Spec Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((Value × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((((simulateQ (beaconRecordsH setup wire) work).run owners).run environment).run before))) :
    sharedCacheH before.2 ≤ sharedCacheH result.2.2 := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact le_refl _
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, called, continued⟩ := supported
    exact (beacon_record_shared_cache setup wire root world stop query owners environment before actual called).trans
      (ih actual.1.1.1 actual.1.1.2 actual.1.2 actual.2 result continued)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sharedCacheH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sharedCacheH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.shared_cache_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.shared_cache_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.shared_cache_rejoin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.shared_cache_rejoin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_effect_shared_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_effect_shared_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_world_effect_shared_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_world_effect_shared_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_native_shared_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_native_shared_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finished_world_effect_shared_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finished_world_effect_shared_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_world_effect_shared_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_world_effect_shared_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_shared_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_shared_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_record_shared_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_record_shared_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_record_program_shared_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_record_program_shared_cache
