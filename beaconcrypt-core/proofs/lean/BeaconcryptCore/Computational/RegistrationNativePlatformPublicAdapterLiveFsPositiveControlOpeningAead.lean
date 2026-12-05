-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlSharedCache
/-! The literal Beacon opening callback preserves its real record marker and complete state. The configured insecure AEAD opens only the original detached body; no commitment, header or installation conclusion follows from this leaf alone. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual Beacon AEAD leaf retains its exact extracted request and all local and persistent coordinates, adding only its original record marker. -/
theorem beacon_open_aead_run {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (request : record.AeadRequest) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : EnvH) (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    ((((beaconRecordsH setup wire (.openAead request)).run owners).run environment).run before) =
      pure (((RegistrationAuthenticationShared.openedBytes
        (RawCtxSourceOpen.baseOpen setup.source.crypto (RegistrationRecordPrimitives.openInput request)), owners),
        {environment with recordRequests := environment.recordRequests ++
          [RegistrationWorldAgreement.recordCall (.openAead request)]}), before) := by
  rfl

/-- The configured deliberately insecure AEAD opens the actual combined body and detached tag for every original key, nonce and associated-data input. -/
theorem control_open_aead_reply
    (hmac : PqxdhSecretInputKdf.HmacSha512) (request : record.AeadRequest)
    (body : Slice U8) (tag : Std.Array U8 16#usize)
    (combined : request.ciphertext.val = body.val ++ tag.val) :
    RegistrationAuthenticationShared.openedBytes (RawCtxSourceOpen.baseOpen
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto hmac)
      (RegistrationRecordPrimitives.openInput request)) = .Some body := by
  have bytes : TranscriptAuthParts.absSlice request.ciphertext =
      TranscriptAuthParts.absSlice body ++ PqxdhRefinement.absBytes tag := by
    simp only [TranscriptAuthParts.absSlice, combined, List.map_append, PqxdhRefinement.absBytes]
  simp only [RegistrationRecordPrimitives.openInput, bytes]
  rw [RawCtxSourceOpen.baseOpen_combined _ _ _ _ _ _ (by simpa only [PqxdhRefinement.absBytes, List.length_map, Std.UScalar.ofNatCore_val_eq] using tag.property)]
  change RegistrationAuthenticationShared.openedBytes (some (TranscriptAuthParts.absSlice body)) = .Some body
  exact RegistrationRawSealBridge.opened_roundtrip body

/-- The literal configured Beacon opening returns the same admitted body, adds the original open marker and preserves the complete persistent state. -/
theorem control_beacon_open_aead_run
    (hmac : PqxdhSecretInputKdf.HmacSha512) (sharedTag : PqxdhSecretInputKdf.RootOutput)
    (wire : RegistrationNativeWire.Wire) (request : record.AeadRequest)
    (body : Slice U8) (tag : Std.Array U8 16#usize)
    (combined : request.ciphertext.val = body.val ++ tag.val)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P Unit) :
    ((((beaconRecordsH
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) wire
      (.openAead request)).run owners).run environment).run before) =
      pure (((.Some body, owners),
        {environment with recordRequests := environment.recordRequests ++
          [RegistrationWorldAgreement.recordCall (.openAead request)]}), before) := by
  rw [beacon_open_aead_run]
  rw [show (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac).source.crypto =
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto hmac from rfl]
  rw [control_open_aead_reply hmac request body tag combined]

attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- The actual same-initial, same-Prepared Runtime has the identical configured opening reply, without any setup equality supplied by a caller. -/
theorem runtime_beacon_open_aead_run
    (initial : RegistrationNativeExperiment.Initial n Unit RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (request : record.AeadRequest) (body : Slice U8) (tag : Std.Array U8 16#usize)
    (combined : request.ciphertext.val = body.val ++ tag.val)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P Unit) :
    let cfg := controlRuntime initial prepared
    ((((beaconRecordsH cfg.setup cfg.wire (.openAead request)).run owners).run environment).run before) =
      pure (((.Some body, owners),
        {environment with recordRequests := environment.recordRequests ++
          [RegistrationWorldAgreement.recordCall (.openAead request)]}), before) := by
  dsimp only
  rw [beacon_open_aead_run]
  change pure (((RegistrationAuthenticationShared.openedBytes (RawCtxSourceOpen.baseOpen
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto controlHmac)
    (RegistrationRecordPrimitives.openInput request)), owners), _), before) = _
  rw [control_open_aead_reply controlHmac request body tag combined]

/-- The exact original post-commitment AEAD program uses its actual admitted request once and retains the original finish result, marker and all states. -/
theorem control_beacon_aead_program_run {Send Receive : Type}
    (hmac : PqxdhSecretInputKdf.HmacSha512) (sharedTag : PqxdhSecretInputKdf.RootOutput)
    (wire : RegistrationNativeWire.Wire) (agreement : agreement.BeaconAgreement)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.Pending Send Receive)
    (request : record.AeadRequest) (body : Slice U8) (tag : Std.Array U8 16#usize)
    (admitted : (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.native
      (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.unused)
      (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.unused) agreement pending).request =
        .ok (.Some request))
    (combined : request.ciphertext.val = body.val ++ tag.val)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P Unit) :
    ((((simulateQ (beaconRecordsH
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) wire)
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program agreement pending)).run owners).run
        environment).run before) =
      pure (((RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.finish agreement pending (.Some body), owners),
        {environment with recordRequests := environment.recordRequests ++
          [RegistrationWorldAgreement.recordCall (.openAead request)]}), before) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program
  rw [admitted]
  simp only [RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.continueWith,
    simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  rw [control_beacon_open_aead_run hmac sharedTag wire request body tag combined]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_open_aead_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_open_aead_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_open_aead_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_open_aead_reply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_open_aead_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_open_aead_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.runtime_beacon_open_aead_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.runtime_beacon_open_aead_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_aead_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_aead_program_run
