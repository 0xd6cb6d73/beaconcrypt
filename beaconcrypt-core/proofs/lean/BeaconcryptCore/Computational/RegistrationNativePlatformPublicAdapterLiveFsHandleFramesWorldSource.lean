-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesWorldServer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsWorldLift
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconAdvanceWorld
/-! Every administrative effect and counted coin/hash callback has its complete original World result. Existing accepted coin, hash and phase laws join the new full hidden-slot install correspondence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhRecordLiftInterface
open PqxdhSecretInputKdf (RootOutput)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
variable {n : Nat}

theorem effects_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (query : (EnvEffects n).Domain) (before : WorldH n) :
    Prod.map id (nativeWorld crypto root) <$>
      simulateQ (CellService.worldZero crypto root) ((effectsH query).run before) =
      (PqxdhRecordLiftWorld.effects query).run (nativeWorld crypto root before) := by
  cases query with
  | inl coin => exact RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.coin_render crypto root coin before
  | inr request =>
      cases request with
      | peerPresent keyId =>
          cases found : before.server with
          | none =>
              simp [effectsH, capabilityH, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability,
                StateT.run, nativeWorld, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
                chargeKindH, PqxdhRecordLiftWorld.chargeEffect, effectKind, found]
          | some saved =>
              simp [effectsH, capabilityH, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability,
                StateT.run, nativeWorld, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
                RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.nativeServer,
                RawCtxGenericRoleStorage.nativeServer,
                chargeKindH, PqxdhRecordLiftWorld.chargeEffect, effectKind, found]
      | ownerPresent owner =>
          simp [effectsH, capabilityH, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability,
            StateT.run, nativeWorld, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
            chargeKindH, PqxdhRecordLiftWorld.chargeEffect, effectKind]
      | appendOwner identity key phase =>
          simp [effectsH, capabilityH, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability,
            StateT.run, nativeWorld, RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.native,
            RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.nativePhase,
            chargeKindH, PqxdhRecordLiftWorld.chargeEffect, effectKind, List.map_append]
      | advanceOwner owner phase =>
          exact RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.advance_owner_world
            (renderKernel crypto root) (CellService.worldZero crypto root) owner phase before
      | installServer keyId binding ref =>
          exact server_install_source crypto root keyId binding ref
            (chargeKindH (effectKind (.inr (.installServer keyId binding ref))) before)
      | installBeacon owner shell ref =>
          exact beacon_install_source crypto root owner shell ref
            (chargeKindH (effectKind (.inr (.installBeacon owner shell ref))) before)
      | hash bytes => exact RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.hash_render crypto root bytes before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.effects_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.effects_source
