-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconInitialRuns
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconChainAssociation
/-! The complete actual first opening matches its original native record controller. The reached reference supplies both directional initializer halves, while template payloads and pure markers retain the same public parser and complete source state. -/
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
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
variable (wire : RegistrationNativeWire.Wire)

theorem opening_initial_source
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (kind : rootReferenceKind (before.2.1.1.roots ready.reference)) :
    Prod.map (renderOpenLocal cfg.setup.source root) (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((openingInitialH cfg.setup wire ready).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((simulateQ (sourceBeaconRecords cfg wire)
          (RegistrationBeaconRecordExecutor.begin
            (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native
              (sourceRoots cfg.setup.source root before.2.1.1) ready))).run owners).run environment)).run
                (projectObserved cfg.setup.source root before) := by
  let native := RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.native
    (sourceRoots cfg.setup.source root before.2.1.1) ready
  let template := RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready
  let afterInitial : EnvH := {environment with recordRequests := environment.recordRequests ++
    [RegistrationWorldAgreement.recordCall (.initialKdf ⟨template.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩)]}
  obtain ⟨send, receive, hRun⟩ := opening_initial_run cfg.setup wire ready owners environment before
  rw [hRun]
  rw [source_opening_initial_run cfg wire native owners environment]
  have parserEq : record.OpenFrameContext.from_frame native.application_ciphertext native.binding.associated_data
      native.candidate.server_binding.identity_key_id =
      record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
        ready.candidate.server_binding.identity_key_id := rfl
  rw [parserEq]
  have sameInitial : {environment with recordRequests := environment.recordRequests ++
      [RegistrationWorldAgreement.recordCall (.initialKdf ⟨native.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩)]} = afterInitial := by
    simp only [afterInitial, RegistrationWorldAgreement.recordCall]
  rw [sameInitial]
  cases parsed : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id with
  | fail error =>
    simp only [continueOpenH, RegistrationBeaconRecordExecutor.continueWith, StateT.run_pure, simulateQ_pure,
      map_pure, renderOpenLocal, renderOpen, RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome,
      Prod.map_def, id_eq, afterInitial, RegistrationWorldAgreement.recordCall]
  | div =>
    simp only [continueOpenH, RegistrationBeaconRecordExecutor.continueWith, StateT.run_pure, simulateQ_pure,
      map_pure, renderOpenLocal, renderOpen, RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome,
      Prod.map_def, id_eq, afterInitial, RegistrationWorldAgreement.recordCall]
  | ok value =>
    cases value with
    | none =>
      simp only [continueOpenH, RegistrationBeaconRecordExecutor.continueWith, StateT.run_pure, simulateQ_pure, map_pure,
        renderOpenLocal, renderOpen, RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome,
        Prod.map_def, id_eq]
      rfl
    | some context =>
      simp only [continueOpenH, RegistrationBeaconRecordExecutor.continueWith]
      obtain ⟨transcript, hKdf⟩ := opening_kdf_run cfg.setup wire ready template send receive context owners afterInitial before
      rw [hKdf]
      rw [source_opening_kdf_run cfg wire native (beaconInitialSourceChains cfg.setup.source native).1
        (beaconInitialSourceChains cfg.setup.source native).2 context owners afterInitial]
      have associated := initial_chains_source cfg.setup.source root (before.2.1.1.roots ready.reference) kind
      cases found : initialChainsH cfg.setup.source (before.2.1.1.roots ready.reference) with
      | none => simp only [found, Option.map_none, reduceCtorEq] at associated
      | some pair =>
        rcases pair with ⟨first, second⟩
        have aligned := beacon_reference_initials cfg.setup.source root before.2.1.1 ready first second kind found
        rw [aligned]
        exact first_cell_source cfg index root exposed wire (sourceRoots cfg.setup.source root before.2.1.1) ready
          template send receive
          (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response cfg.setup.source.crypto
            (RawCtxChainSend.nativeRequest receive))).1
          (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response cfg.setup.source.crypto
            (RawCtxChainSend.nativeRequest receive))).2 context transcript owners
          {afterInitial with recordRequests := afterInitial.recordRequests ++
            [RegistrationWorldAgreement.recordCall (.ratchetKdf (RawCtxChainSend.nativeRequest receive))]}
          before first second found

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_initial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_initial_source
