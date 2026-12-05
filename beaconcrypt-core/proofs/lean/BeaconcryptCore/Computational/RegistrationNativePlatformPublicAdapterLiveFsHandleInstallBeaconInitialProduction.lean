-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconInstallWorld
import BeaconcryptCore.Computational.PqxdhServerAuthBeaconFactor
import BeaconcryptCore.Computational.PqxdhServerAuthCtxMaterial
import BeaconcryptCore.Computational.PqxdhPhase2InputBytes
/-! The actual production initializer supplies the two original directional halves. Its first Beacon publication retains the distinct old and next receive coordinates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord

theorem post_birth_beacon (first second : ChainH) :
    postBirthH true first second = .ok (PqxdhServerAuthBeaconFirstOpening.published second first) := rfl

theorem beacon_initial_production (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (agreement : agreement.BeaconAgreement) :
    pqxdh.concrete.resume_initial_ratchet_kdf (beaconInitial agreement).pending
      (RawCtxSourceHkdf.initialResponse crypto.crypto ⟨agreement.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩) =
      .ok ⟨PqxdhServerAuthBeaconFirstOpening.initial
        (RawCtxFreshChainCut.concreteChain (RawCtxSelectedInitialSecond.secondChain
          (PqxdhServerAuthKeySchedule.initializer crypto (RawCtxSelectedQueryTrace.rootVector agreement.root))))
        (RawCtxFreshChainCut.concreteChain (PqxdhSecretInputKdf.first32
          (PqxdhServerAuthKeySchedule.initializer crypto (RawCtxSelectedQueryTrace.rootVector agreement.root))))⟩ := by
  let root := RawCtxSelectedQueryTrace.rootVector agreement.root
  have bytes : PqxdhRootTableInitialization.rootArray root = agreement.root.bytes := by
    change PqxdhRootTableInitialization.rootArray
      (PqxdhPhase2InputBytes.word agreement.root.bytes) = agreement.root.bytes
    exact PqxdhPhase2InputBytes.word_roundtrip agreement.root.bytes
  have actual := PqxdhBeaconPhase2Publication.normalInitial_exact
    (PqxdhInitialRatchetComplementarity.beaconPending (PqxdhRootTableInitialization.rootArray root))
    (RawCtxSourceHkdf.initialResponse crypto.crypto
      (PqxdhInitialRatchetComplementarity.beaconPending (PqxdhRootTableInitialization.rootArray root)).request)
  rw [PqxdhServerAuthBeaconFactor.initial_source crypto root] at actual
  rw [← (PqxdhServerAuthCtxMaterial.initial_chains crypto root).1,
      ← (PqxdhServerAuthCtxMaterial.initial_chains crypto root).2] at actual
  change pqxdh.concrete.resume_initial_ratchet_kdf
    (PqxdhInitialRatchetComplementarity.beaconPending (PqxdhRootTableInitialization.rootArray root))
    (RawCtxSourceHkdf.initialResponse crypto.crypto
      ⟨PqxdhRootTableInitialization.rootArray root, ratchet.INITIAL_RATCHET_INFO⟩) =
    .ok ⟨PqxdhServerAuthBeaconFirstOpening.initial
      (RawCtxFreshChainCut.concreteChain (RawCtxSelectedInitialSecond.secondChain
        (PqxdhServerAuthKeySchedule.initializer crypto root)))
      (RawCtxFreshChainCut.concreteChain (PqxdhSecretInputKdf.first32
        (PqxdhServerAuthKeySchedule.initializer crypto root)))⟩ at actual
  simpa only [beaconInitial, bytes] using actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.post_birth_beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.post_birth_beacon
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_initial_production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_initial_production
