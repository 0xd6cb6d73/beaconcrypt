-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlAdHashReceipts
/-! The actual Finish preparation retains the digest used in its returned authenticated response at the exact shared-ROM address. The original owner lookup and InitSent facts are local prefix boundaries. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
variable {n : Nat} {P KemSK I : Type} {base : OracleSpec I}

/-- Every actual active control preparation retains its own returned response's AD digest and the complete reached shared cache after both real hashes. -/
theorem control_prepare_active_ad_receipt
    (root : PqxdhSecretInputKdf.RootOutput) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State control) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n control P KemSK)
    (result : ((Prepared control × RegistrationNativeBeaconFrontend.State control) × EnvH) ×
      (List (Option CellService.Handle) × StateH n control P KemSK))
    (supported : result ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((((prepareActiveH setup index owner oneTime pending aborted (some packet)).run owners).run environment).run before))) :
    ∃ digest : CtxRomAuth.CtxDigest,
      result.1.1.1 = .authenticated owner oneTime (RegistrationResponseExecutor.acceptedResponse pending packet digest) ∧
      sharedCacheH before.2 ≤ sharedCacheH result.2.2 ∧
      sharedCacheH result.2.2 ((), RegistrationResponseExecutor.adPayload pending packet) = some digest := by
  simp only [prepareActiveH, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, called, continued⟩ := supported
  obtain ⟨digest, accepted, extended, cached⟩ := control_prefix_ad_shared_receipt setup index setup.source root world stop
    pending aborted packet owners environment before middle called
  rw [accepted] at continued
  simp only [prepareChoiceH, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at continued
  cases continued
  exact ⟨digest, rfl, extended, cached⟩

/-- The same actual present InitSent preparation internally selects the active path and retains its returned AD digest at the exact shared-cache transcript. -/
theorem control_prepare_finish_ad_receipt
    (root : PqxdhSecretInputKdf.RootOutput) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State control) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n control P KemSK)
    (result : ((Prepared control × RegistrationNativeBeaconFrontend.State control) × EnvH) ×
      (List (Option CellService.Handle) × StateH n control P KemSK))
    (found : owners[index]? = some owner) (phase : owner.phase = .initSent pending oneTime)
    (supported : result ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((((prepareFinishH setup index (some packet)).run owners).run environment).run before))) :
    ∃ digest : CtxRomAuth.CtxDigest,
      result.1.1.1 = .authenticated owner oneTime (RegistrationResponseExecutor.acceptedResponse pending packet digest) ∧
      sharedCacheH before.2 ≤ sharedCacheH result.2.2 ∧
      sharedCacheH result.2.2 ((), RegistrationResponseExecutor.adPayload pending packet) = some digest := by
  rw [prepare_finish_active_run setup index owner oneTime pending packet owners environment before found phase] at supported
  exact control_prepare_active_ad_receipt root world stop setup index owner oneTime pending
    ⟨pending.control.expected_server_binding.identity_key_id⟩ packet owners environment before result supported

/-- The original present InitSent call has a supported complete result whose authenticated response and cached AD digest are the very same witness. -/
theorem control_prepare_finish_ad_supported
    (root : PqxdhSecretInputKdf.RootOutput) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner control) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State control) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n control P KemSK)
    (found : owners[index]? = some owner) (phase : owner.phase = .initSent pending oneTime) :
    ∃ digest : CtxRomAuth.CtxDigest,
      ∃ result : ((Prepared control × RegistrationNativeBeaconFrontend.State control) × EnvH) ×
        (List (Option CellService.Handle) × StateH n control P KemSK),
      result ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((prepareFinishH setup index (some packet)).run owners).run environment).run before)) ∧
      result.1.1.1 = .authenticated owner oneTime (RegistrationResponseExecutor.acceptedResponse pending packet digest) ∧
      sharedCacheH before.2 ≤ sharedCacheH result.2.2 ∧
      sharedCacheH result.2.2 ((), RegistrationResponseExecutor.adPayload pending packet) = some digest := by
  obtain ⟨result, supported⟩ := OracleComp.support_nonempty
    (simulateQ (CellService.impl setup.source world stop + CellService.coins)
      ((((prepareFinishH setup index (some packet)).run owners).run environment).run before))
  obtain ⟨digest, accepted, extended, cached⟩ := control_prepare_finish_ad_receipt root world stop setup index owner
    oneTime pending packet owners environment before result found phase supported
  exact ⟨digest, result, supported, accepted, extended, cached⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_active_ad_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_active_ad_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_finish_ad_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_finish_ad_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_finish_ad_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_finish_ad_supported
