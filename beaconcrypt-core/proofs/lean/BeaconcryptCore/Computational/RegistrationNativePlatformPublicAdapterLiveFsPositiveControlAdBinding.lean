-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCachedRootCorrespondence
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPreparedAdCache
/-! The same actual Server AD receipt and Beacon response hash address complete identical associated data in one shared reached cache. Original signed Init-field provenance remains an explicit local boundary for the concrete prefix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Exact forward response fields and the same two cached AD receipts give completed associated-data equality, without a collision or inverse assumption. -/
theorem cached_server_beacon_ad
    (binding : session.RegistrationBinding) (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (bytes : alloc.vec.Vec U8) (after : StateH n source P KemSK)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (digest : CtxRomAuth.CtxDigest)
    (fields : binding.init_fields = pending.binding.init_fields)
    (response : BuildCommitmentFields descriptor bytes after)
    (serverReceipt : BuildAdReceipt binding descriptor after)
    (decoded : RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
      (TranscriptAuthParts.absSlice bytes) = some packet)
    (beaconReceipt : sharedCacheH after ((), RegistrationResponseExecutor.adPayload pending packet) = some digest) :
    descriptor.binding.associated_data =
      (RegistrationResponseExecutor.acceptedResponse pending packet digest).binding.associated_data := by
  obtain ⟨ad, serverDigest, initial, bound, candidate, input, resumed, projected, serverCached⟩ := serverReceipt
  obtain ⟨record, header, completed, commitment, view, _state, _material, _sequence, _plaintext,
    _encoding, _prefixed, _associated, _sender, _headerBytes, completedCandidate, _binding, _frame,
    _cached, publication, readback⟩ := response
  have packetEq := Option.some.inj (readback.symm.trans decoded)
  obtain ⟨identity, ephemeral, kem, key, _body⟩ := publication
  have publicFields : RegistrationAd.serverView ad.candidate = RegistrationAd.responseView packet.public := by
    rw [← packetEq]
    change RegistrationAd.serverView ad.candidate = ⟨view.identity_key, view.ephemeral_key, view.kem_cipher_text, view.key_id⟩
    rw [identity, ephemeral, kem, key, completedCandidate, candidate]
    rfl
  have agreed := RegistrationAdHashAgreement.accepted_response_agreement (sharedCacheH after)
    (RegistrationBoundKeySchedule.restoreAd ad RegistrationBoundKeySchedule.zero) pending packet
    (by simpa only [RegistrationBoundKeySchedule.restoreAd, bound] using fields)
    publicFields input serverDigest digest serverCached beaconReceipt initial resumed
  exact (congrArg (fun value : RegistrationBoundKeySchedule.PublicInitial => value.binding.associated_data) projected).symm.trans agreed.2

open RegistrationNativePlatformPublicAdapterLiveFsCellService
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "PreparedResult" => ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared control × RegistrationNativeBeaconFrontend.State control) × EnvH) × (List (Option CellService.Handle) × StateH n control Unit Unit)
local notation "EntryResult" => ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × RegistrationNativeBeaconFrontend.State control) × EnvH) × (List (Option CellService.Handle) × StateH n control Unit Unit)

/-- The same actual preparation and literal saved-owner Entry keep both AD receipts in the actual common cache and derive associated-data equality for their own authenticated response. -/
theorem control_prepared_entry_ad_agreement
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (root : PqxdhSecretInputKdf.RootOutput) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (index rootIndex : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State control) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n control Unit Unit)
    (preparation : PreparedResult) (result : EntryResult)
    (digest : CtxRomAuth.CtxDigest)
    (binding : session.RegistrationBinding) (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (bytes : alloc.vec.Vec U8)
    (found : owners[index]? = some owner) (phase : owner.phase = .initSent pending oneTime)
    (fields : binding.init_fields = pending.binding.init_fields)
    (response : BuildCommitmentFields descriptor bytes result.2.2)
    (serverReceipt : BuildAdReceipt binding descriptor result.2.2)
    (decoded : RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire
      (TranscriptAuthParts.absSlice bytes) = some packet)
    (supported : preparation ∈ support (simulateQ
      (CellService.impl (controlRuntime initial prepared).setup.source world stop + CellService.coins)
      ((((prepareFinishH (controlRuntime initial prepared).setup index (some packet)).run owners).run environment).run before)))
    (authenticated : preparation.1.1.1 = .authenticated owner oneTime
      (RegistrationResponseExecutor.acceptedResponse pending packet digest))
    (entry : result ∈ support (simulateQ
      (CellService.impl (controlRuntime initial prepared).setup.source world stop + CellService.coins)
      ((((simulateQ (beaconDriverH (controlRuntime initial prepared).setup (controlRuntime initial prepared).selected
        (controlRuntime initial prepared).pairs (controlRuntime initial prepared).publicKey
        (controlRuntime initial prepared).challenge exposed owner oneTime rootIndex)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon
          (RegistrationResponseExecutor.acceptedResponse pending packet digest))).run preparation.1.1.2).run
        preparation.1.2).run preparation.2))) :
    descriptor.binding.associated_data =
      (RegistrationResponseExecutor.acceptedResponse pending packet digest).binding.associated_data := by
  let cfg := controlRuntime initial prepared
  let cells := CellService.impl cfg.setup.source world stop + CellService.coins
  obtain ⟨actualDigest, actualAuth, _growth, cached⟩ := control_prepare_finish_ad_receipt root world stop
    cfg.setup index owner oneTime pending packet owners environment before preparation found phase supported
  have acceptedEq := (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared.authenticated.inj
    (actualAuth.symm.trans authenticated)).2.2
  have kept := beacon_driver_program_shared_cache_frame cells cfg.setup cfg.selected cfg.pairs cfg.publicKey
    cfg.challenge exposed owner oneTime rootIndex
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon
      (RegistrationResponseExecutor.acceptedResponse pending packet digest))
    preparation.1.1.2 preparation.1.2 preparation.2 result entry
  have cachedAfter : sharedCacheH result.2.2 ((), RegistrationResponseExecutor.adPayload pending packet) = some actualDigest := by
    rw [kept]
    exact cached
  have agreed := cached_server_beacon_ad binding descriptor bytes result.2.2 pending packet actualDigest
    fields response serverReceipt decoded cachedAfter
  rw [acceptedEq] at agreed
  exact agreed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_server_beacon_ad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cached_server_beacon_ad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepared_entry_ad_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepared_entry_ad_agreement
