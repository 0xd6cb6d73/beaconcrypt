-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconOpeningCellSource
/-! Production initial receive uses the exact complementary source halves and the literal retained frame parser. The original source derivation callbacks append only their public constructor markers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots

noncomputable def beaconInitialSourceChains (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (agreement : agreement.BeaconAgreement) : RatchetChain × RatchetChain :=
  (RawCtxFreshChainCut.concreteChain (RawCtxSelectedInitialSecond.secondChain
      (PqxdhServerAuthKeySchedule.initializer crypto (RawCtxSelectedQueryTrace.rootVector agreement.root))),
    RawCtxFreshChainCut.concreteChain (PqxdhSecretInputKdf.first32
      (PqxdhServerAuthKeySchedule.initializer crypto (RawCtxSelectedQueryTrace.rootVector agreement.root))))

theorem beacon_initial_source_resume (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (agreement : agreement.BeaconAgreement) :
    (beaconInitial agreement).resume (.Some (RawCtxSourceHkdf.initialResponse crypto.crypto
      ⟨agreement.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩)) = (do
      let parsed ← record.OpenFrameContext.from_frame agreement.application_ciphertext
        agreement.binding.associated_data agreement.candidate.server_binding.identity_key_id
      match parsed with
      | .None => do
        let aborted ← pqxdh.beacon_abort_candidate agreement.candidate
        .ok (.Err aborted)
      | .Some context => .ok (.Ok (.KdfRequested
          (beaconRecordKdf agreement (beaconInitialSourceChains crypto agreement).1
            (beaconInitialSourceChains crypto agreement).2 context)))) := by
  rw [BeaconcryptCore.Refinement.RegistrationRecords.beacon_initial_request_refines, beacon_initial_production]
  simp only [bind_tc_ok, record_effects.begin_record_receive, bind_assoc]
  congr 1
  funext parsed
  cases parsed with
  | none => rfl
  | some context =>
    simp only [bind_assoc]
    change (do
      let effect ← ratchet.concrete.begin_receive
        ⟨RawCtxChainInterpretation.mapChains id id
          (PqxdhServerAuthBeaconFirstOpening.initial (beaconInitialSourceChains crypto agreement).1
            (beaconInitialSourceChains crypto agreement).2)⟩ 1#u64 context
      let received ← record_effects.normalize_receive effect
      registration.normalize_beacon_open agreement received) = _
    rw [first_receive_begin_exact]
    rfl

theorem beacon_parser_public (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) :
    record.OpenFrameContext.from_frame
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native roots ready).application_ciphertext
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native roots ready).binding.associated_data
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native roots ready).candidate.server_binding.identity_key_id =
    record.OpenFrameContext.from_frame
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready).application_ciphertext
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready).binding.associated_data
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready).candidate.server_binding.identity_key_id := rfl

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (wire : RegistrationNativeWire.Wire)

theorem source_beacon_initial_callback_run (request : ratchet.InitialRatchetKdfRequest)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH) :
    (((sourceBeaconRecords cfg wire (.initialKdf request)).run owners).run environment) =
      pure ((.Some (RawCtxSourceHkdf.initialResponse cfg.setup.source.crypto request), owners),
        {environment with recordRequests := environment.recordRequests ++ [RegistrationWorldAgreement.recordCall (.initialKdf request)]}) := rfl

theorem source_beacon_ratchet_callback_run (request : ratchet.SymmetricRatchetKdfRequest)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH) :
    (((sourceBeaconRecords cfg wire (.ratchetKdf request)).run owners).run environment) =
      pure ((.Some (RawCtxSourceHkdf.response cfg.setup.source.crypto request), owners),
        {environment with recordRequests := environment.recordRequests ++ [RegistrationWorldAgreement.recordCall (.ratchetKdf request)]}) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconInitialSourceChains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconInitialSourceChains
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_initial_source_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_initial_source_resume
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_parser_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_parser_public
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_initial_callback_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_initial_callback_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_ratchet_callback_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_ratchet_callback_run
