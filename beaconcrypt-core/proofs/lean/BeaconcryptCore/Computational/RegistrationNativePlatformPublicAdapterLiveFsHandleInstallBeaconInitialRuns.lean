-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconKdfRuns
/-! Both initial record controllers append their original initial marker before the common public frame parser. Every parser failure and rejection is retained, and only a parsed context enters the exact first KDF constructor. -/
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

theorem opening_initial_run (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ∃ send receive : RatchetChain,
      ((((openingInitialH setup wire ready).run owners).run environment).run before) =
        ((((continueOpenH (record.OpenFrameContext.from_frame ready.applicationCiphertext
          ready.binding.associated_data ready.candidate.server_binding.identity_key_id)
          (fun parsed => match parsed with
            | .None => pure (openingRejectedH ready)
            | .Some context => openingKdfH setup wire ready
                (beaconRecordKdf (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready)
                  send receive context))).run owners).run
                    {environment with recordRequests := environment.recordRequests ++
                      [RegistrationWorldAgreement.recordCall (.initialKdf
                        ⟨(RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready).root.bytes,
                          ratchet.INITIAL_RATCHET_INFO⟩)]}).run before) := by
  let agreement := RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready
  obtain ⟨send, receive, resumed⟩ := beacon_initial_resume agreement
    (RawCtxSourceHkdf.initialResponse setup.source.crypto ⟨agreement.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩)
  refine ⟨send, receive, ?_⟩
  simp only [openingInitialH, beacon_initial_begin, continueOpenH, beacon_initial_request, StateT.run_bind]
  rw [beacon_initial_callback setup wire ⟨agreement.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩ owners environment before,
    pure_bind, resumed]
  dsimp only [agreement, RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template]
  cases parsed : record.OpenFrameContext.from_frame ready.applicationCiphertext
      ready.binding.associated_data ready.candidate.server_binding.identity_key_id with
  | fail error => rfl
  | div => rfl
  | ok value => cases value <;> rfl

variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (wire : RegistrationNativeWire.Wire)

theorem source_opening_initial_run (agreement : agreement.BeaconAgreement)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH) :
    (((simulateQ (sourceBeaconRecords cfg wire) (RegistrationBeaconRecordExecutor.begin agreement)).run owners).run environment) =
      (((simulateQ (sourceBeaconRecords cfg wire)
        (RegistrationBeaconRecordExecutor.continueWith
          (record.OpenFrameContext.from_frame agreement.application_ciphertext agreement.binding.associated_data
            agreement.candidate.server_binding.identity_key_id)
          (fun parsed => match parsed with
          | .None => pure (do
              let aborted ← pqxdh.beacon_abort_candidate agreement.candidate
              .ok (.Err aborted))
          | .Some context => RegistrationBeaconRecordExecutor.program (.KdfRequested
              (beaconRecordKdf agreement (beaconInitialSourceChains cfg.setup.source agreement).1
                (beaconInitialSourceChains cfg.setup.source agreement).2 context))))).run owners).run
                  {environment with recordRequests := environment.recordRequests ++
                    [RegistrationWorldAgreement.recordCall (.initialKdf
                      ⟨agreement.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩)]}) := by
  simp only [RegistrationBeaconRecordExecutor.begin, beacon_initial_begin, RegistrationBeaconRecordExecutor.continueWith,
    RegistrationBeaconRecordExecutor.fromInitial, beacon_initial_request, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rw [source_beacon_initial_callback_run cfg wire ⟨agreement.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩ owners environment,
    pure_bind, beacon_initial_source_resume]
  cases parsed : record.OpenFrameContext.from_frame agreement.application_ciphertext agreement.binding.associated_data
      agreement.candidate.server_binding.identity_key_id with
  | fail error => rfl
  | div => rfl
  | ok value => cases value <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_initial_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_initial_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_opening_initial_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_opening_initial_run
