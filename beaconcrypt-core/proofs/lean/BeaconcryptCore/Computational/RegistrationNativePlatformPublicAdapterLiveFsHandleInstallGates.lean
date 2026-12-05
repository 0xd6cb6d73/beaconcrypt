-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallServiceSource
/-! Actual Server admission leaves retain the complete stored pin, charged peer occupancy, shared AD hash and external reservation order. Their source state and reference frames are derived from the concrete handlers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem source_pin_pure (pin : session.ServerAuthenticationPin) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin
      (n := n) (RegistrationNativePlatformMldsaProgram.coins (Platform := P)) pin = pure (.ok (.Some pin)) := by
  funext before platform
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin,
    StateT.run]
  rfl

/-- The original complete stored pin is selected without a hash, primitive or platform effect. -/
theorem pin_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (pin : session.ServerAuthenticationPin)
    (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
      ((pinSelectionH pin).run before) =
      (byteLocalWork (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin
        RegistrationNativePlatformMldsaProgram.coins pin)).run (projW crypto root before) := by
  rw [source_pin_pure, local_work_pure]
  simp only [pinSelectionH, StateT.run_pure, simulateQ_pure, map_pure, Prod.map_def, id_eq]

/-- Charged peer occupancy observes the same projected vacancy while preserving every unrelated source field. -/
theorem peer_present_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (keyId : U64) (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
      ((worldWorkH (effectsH (.inr (.peerPresent keyId)))).run before) =
      (byteLocalWork (RegistrationNativePlatformServerCompletion.capability
        RegistrationNativePlatformMldsaProgram.coins (.peerPresent keyId))).run (projW crypto root before) := by
  rw [byte_capability_native]
  simp only [effectsH, capabilityH, worldWorkH, nativeWorkH, StateT.run,
    simulateQ_pure, map_pure, byteWorld, PqxdhRecordLiftWorld.effects,
    PqxdhRecordLiftWorld.capability, projW, renderWord]
  simp only [Prod.map_def, id_eq, projW, renderWord,
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
    renderNative, renderEnvironment,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore,
    chargeKindH, PqxdhRecordLiftWorld.chargeEffect]
  cases before.1.1.server.world.world.server with
  | none => simp only [Option.map_none, Option.bind_none, Option.isSome_none]
  | some existing =>
      cases occupied : existing.records.server.peers keyId <;> simp [occupied, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.nativeServer,
        RawCtxGenericRoleStorage.nativeServer]

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  simpa only [StateT.run, Prod.map_def, id_eq] using StateT.run_map f work before

/-- The actual AD hash retains its original full shared cache, digest reply and complete byte Word poststate. -/
theorem ad_hash_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (request : registration.HashRequest)
    (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
      ((adHashH request).run before) =
      (byteLocalWork (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash
        RegistrationNativePlatformMldsaProgram.coins request)).run (projW crypto root before) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash,
    local_work_bind, local_work_pure]
  have compared := congrArg (fun work =>
    Prod.map (fun digest => core.option.Option.Some (RegistrationAuthenticationShared.digestArray digest)) id <$> work)
    (word_hash_render crypto root (RegistrationInputs.hashBytes request) before)
  simp only [adHashH, bind_pure_comp, map_apply, StateT.run, simulateQ_map,
    Prod.map_def, id_eq, Functor.map_map] at compared ⊢
  convert compared using 1
  rw [byte_capability_native]

/-- Actual AD hashing preserves the original private reference fields while retaining its reached shared World. -/
theorem ad_hash_frame (request : registration.HashRequest)
    (before : StateH n source P KemSK)
    (result : RegistrationServerAdHash.DigestReply × StateH n source P KemSK)
    (supported : result ∈ support ((adHashH request).run before)) : ReferenceFrame before result.2 := by
  simp only [adHashH, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact world_frame _ before actual first

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.pin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.pin_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.peer_present_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.peer_present_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.ad_hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.ad_hash_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.ad_hash_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.ad_hash_frame
