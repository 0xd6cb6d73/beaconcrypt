-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBundleProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityBundle
/-! Actual supported H publication is related to the same original free Bundle result, preserving both local states and its complete actual reached H state. The source freshness inputs here are the local owner lookup and phase already supplied by actual Create; no whole-method success or source equation is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhSecretInputKdf (RootOutput HmacSha512)
variable {n : Nat} (tag : RootOutput) (hmac : HmacSha512)
variable (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity
  (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac))
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × Unit))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
local notation "TS" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup tag hmac
local notation "actualWriter" => RegistrationNativePlatformConcreteSource.writer (Platform := Unit) (E := Unit) (fun _ => pure (core.result.Result.Ok ()))
local notation "actualTrusted" => trustedCreateH (n := n) (source := source) (P := Unit) TS checks representation created selected pairs publicKey challenge
local notation "actualBundle" => bundleH (n := n) (source := source) (P := Unit) TS checks representation created selected pairs publicKey challenge actualWriter

/-- Every actual H Bundle result retains its complete fresh rejoin and a supported original free-source public result. -/
theorem bundle_free_supported (world : CellService.World) (stop : Direction → Nat)
    (index : Nat)
    (before : StateH n source Unit Unit)
    (result : RustM (Option (alloc.vec.Vec U8)) × StateH n source Unit Unit)
    (supported : result ∈ support (simulateQ (CellService.impl (TS).source world stop + CellService.coins)
      ((actualBundle index).run before))) :
    ∃ ownersAfter envAfter reached,
      result.2 = RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH ownersAfter envAfter reached ∧
      ((RegistrationNativePlatformBundleEncodingMap.optional
        (fun bytes : alloc.vec.Vec U8 => TranscriptAuthParts.absSlice bytes) result.1, ownersAfter), envAfter) ∈ support
        (((RegistrationNativeBeaconFrontend.bundle (n := n)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) source
          RegistrationNativeConcreteCodec.wire index).run (maskNativeH before.1.1).beacons).run
            (envPartH (maskNativeH before.1.1).server.world)) := by
  have raw := PqxdhDeploymentEnvironment.support_simulateQ_subset
    (CellService.impl (TS).source world stop + CellService.coins) ((actualBundle index).run before) supported
  simp only [bundleH, RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run, support_map] at raw
  obtain ⟨⟨⟨⟨reply, ownersAfter⟩, envAfter⟩, reached⟩, bodySupported, returned⟩ := raw
  have agreement := bundle_tagged_body (n := n) tag hmac checks representation created selected pairs publicKey challenge index
  dsimp only at agreement
  have mapped : (((RegistrationNativePlatformBundleEncodingMap.optional
      (fun bytes : alloc.vec.Vec U8 => TranscriptAuthParts.absSlice bytes) reply, ownersAfter), envAfter), reached) ∈ support
      ((((RegistrationNativePlatformGenericBundle.liftLegacy actualTrusted
        (RegistrationNativeBeaconFrontend.bundle
          (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) source
          RegistrationNativeConcreteCodec.wire index)).run (maskNativeH before.1.1).beacons).run
            (envPartH (maskNativeH before.1.1).server.world)).run
              ((maskNativeH before.1.1, before.1.2), before.2)) := by
    rw [← agreement]
    simp only [StateT.run_map, support_map]
    exact ⟨(((reply, ownersAfter), envAfter), reached), bodySupported, rfl⟩
  have original : ((RegistrationNativePlatformBundleEncodingMap.optional
      (fun bytes : alloc.vec.Vec U8 => TranscriptAuthParts.absSlice bytes) reply, ownersAfter), envAfter) ∈ support
      (((RegistrationNativeBeaconFrontend.bundle (n := n)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac) source
        RegistrationNativeConcreteCodec.wire index).run (maskNativeH before.1.1).beacons).run
          (envPartH (maskNativeH before.1.1).server.world)) := by
    apply OracleComp.support_simulateQ_run'_subset actualTrusted _
      ((maskNativeH before.1.1, before.1.2), before.2)
    rw [StateT.run'_eq, support_map]
    exact ⟨_, mapped, rfl⟩
  refine ⟨ownersAfter, envAfter, reached, (congrArg Prod.snd returned).symm, ?_⟩
  simpa only [← returned] using original

/-- Every actual supported first publication of the same fresh owner returns its own actual packet bytes. -/
theorem bundle_reply (world : CellService.World) (stop : Direction → Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (before : StateH n source Unit Unit)
    (present : before.1.1.beacons[index]? = some owner) (fresh : owner.phase = .fresh)
    (result : RustM (Option (alloc.vec.Vec U8)) × StateH n source Unit Unit)
    (supported : result ∈ support (simulateQ (CellService.impl (TS).source world stop + CellService.coins)
      ((actualBundle index).run before))) :
    ∃ raw, result.1 = .ok (some raw) := by
  obtain ⟨ownersAfter, envAfter, reached, frame, original⟩ := bundle_free_supported
    tag hmac checks representation created selected pairs publicKey challenge world stop index before result supported
  obtain ⟨bytes, published⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityBundle.bundle_success
    (n := n) hmac index owner (maskNativeH before.1.1).beacons
      (envPartH (maskNativeH before.1.1).server.world) present fresh _ original
  rcases result with ⟨reply, after⟩
  cases reply with
  | fail error => simp [RegistrationNativePlatformBundleEncodingMap.optional] at published
  | div => simp [RegistrationNativePlatformBundleEncodingMap.optional] at published
  | ok value =>
    cases value with
    | none => simp [RegistrationNativePlatformBundleEncodingMap.optional] at published
    | some raw => exact ⟨raw, rfl⟩


/-- The same actually present fresh owner has a supported complete publication result in every fixed cell world. -/
theorem bundle_exists (world : CellService.World) (stop : Direction → Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (before : StateH n source Unit Unit)
    (present : before.1.1.beacons[index]? = some owner) (fresh : owner.phase = .fresh) :
    ∃ raw after, (.ok (some raw), after) ∈ support
      (simulateQ (CellService.impl (TS).source world stop + CellService.coins) ((actualBundle index).run before)) := by
  obtain ⟨⟨reply, after⟩, supported⟩ := OracleComp.support_nonempty
    (simulateQ (CellService.impl (TS).source world stop + CellService.coins) ((actualBundle index).run before))
  obtain ⟨raw, same⟩ := bundle_reply tag hmac checks representation created selected pairs publicKey challenge
    world stop index owner before present fresh (reply, after) supported
  exact ⟨raw, after, same ▸ supported⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_free_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_free_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.bundle_exists
