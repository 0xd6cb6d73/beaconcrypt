-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconInitialSourceShape
/-! Both literal first-derivation prefixes retain their production callback marker and enter the exact commitment phase. The opaque controller may use arbitrary template payloads because the subsequent cell controller replaces those payloads. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

theorem opening_kdf_run (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (agreement : agreement.BeaconAgreement) (send receive : RatchetChain) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ∃ transcript,
      ((((openingKdfH setup wire ready (beaconRecordKdf agreement send receive context)).run owners).run environment).run before) =
        ((((openingCellH setup wire ready
          (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native id id agreement
            (PqxdhServerAuthBeaconFirstOpening.opening send receive
              (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response setup.source.crypto
                (RawCtxChainSend.nativeRequest receive))).1
              (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response setup.source.crypto
                (RawCtxChainSend.nativeRequest receive))).2 context) transcript)).run owners).run
                  {environment with recordRequests := environment.recordRequests ++
                    [RegistrationWorldAgreement.recordCall (.ratchetKdf (RawCtxChainSend.nativeRequest receive))]}).run before) := by
  obtain ⟨transcript, resumed⟩ := beacon_record_resume_total agreement send receive context
    (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest receive))
  refine ⟨transcript, ?_⟩
  simp only [openingKdfH, beacon_record_request, continueOpenH, StateT.run_bind]
  rw [beacon_ratchet_callback setup wire (RawCtxChainSend.nativeRequest receive) owners environment before, pure_bind]
  rw [resumed]
  rfl

variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (wire : RegistrationNativeWire.Wire)

theorem source_opening_kdf_run (agreement : agreement.BeaconAgreement) (send receive : RatchetChain)
    (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH) :
    (((simulateQ (sourceBeaconRecords cfg wire)
      (RegistrationBeaconRecordExecutor.program (.KdfRequested (beaconRecordKdf agreement send receive context)))).run owners).run
        environment) =
      (((simulateQ (sourceBeaconRecords cfg wire)
        (firstCommitmentProgram agreement send receive
          (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response cfg.setup.source.crypto
            (RawCtxChainSend.nativeRequest receive))).1
          (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response cfg.setup.source.crypto
            (RawCtxChainSend.nativeRequest receive))).2 context)).run owners).run
              {environment with recordRequests := environment.recordRequests ++
                [RegistrationWorldAgreement.recordCall (.ratchetKdf (RawCtxChainSend.nativeRequest receive))]}) := by
  let response := RawCtxSourceHkdf.response cfg.setup.source.crypto (RawCtxChainSend.nativeRequest receive)
  let derived := RawCtxInterpretedReceive.decodeResponse response
  obtain ⟨transcript, built⟩ := BeaconcryptCore.PanicFreedom.build_commitment_transcript_ok
    derived.2.key.bytes derived.2.nonce.bytes context.associated_data context.tag 1#u64 context.sender_kid
  have programEq : firstCommitmentProgram agreement send receive derived.1 derived.2 context =
      RegistrationBeaconRecordExecutor.program (.CommitmentRequested
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native id id agreement
          (PqxdhServerAuthBeaconFirstOpening.opening send receive derived.1 derived.2 context) transcript)) := by
    unfold firstCommitmentProgram
    rw [built]
  have resumed := beacon_record_resume agreement send receive context response
  rw [built] at resumed
  simp only [bind_tc_ok] at resumed
  change (((simulateQ (sourceBeaconRecords cfg wire)
    (RegistrationBeaconRecordExecutor.program (.KdfRequested (beaconRecordKdf agreement send receive context)))).run owners).run
      environment) = (((simulateQ (sourceBeaconRecords cfg wire)
        (firstCommitmentProgram agreement send receive derived.1 derived.2 context)).run owners).run _)
  rw [programEq]
  rw [RegistrationBeaconRecordExecutor.program.eq_def (.KdfRequested (beaconRecordKdf agreement send receive context))]
  simp only [beacon_record_request, RegistrationBeaconRecordExecutor.continueWith,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rw [source_beacon_ratchet_callback_run cfg wire (RawCtxChainSend.nativeRequest receive) owners environment, pure_bind]
  rw [resumed]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_kdf_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_kdf_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_opening_kdf_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_opening_kdf_run
