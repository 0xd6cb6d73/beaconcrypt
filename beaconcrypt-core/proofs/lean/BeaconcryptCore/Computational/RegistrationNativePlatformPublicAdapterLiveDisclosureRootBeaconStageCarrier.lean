-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysicalSource
/-! The current maintained source carrier identifies the literal InitSent object of an actual native pending owner. No object, phase or native/source run correspondence is supplied separately by the caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageCarrier
open BeaconcryptCore.Refinement
variable {n : Nat} {I KemSK R P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

/-- An actual pending native owner determines its same stored InitSent source object internally, including the identical pending descriptor. -/
theorem active (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source × P)
    (objects : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views setup.joint created credential current)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (selected : current.1.beacons[index]? = some owner) (phase : owner.phase = .initSent pending oneTime) :
    ∃ (self : beaconcrypt_public_wrapper.beacon.Beacon)
      (prekey actualOneTime : beaconcrypt_crypto.crypto_kx.KeyPair) (kem : beaconcrypt_crypto.crypto_kem.mlkem768.KeyPair),
      objects.objects.beacons index = some self ∧ self.state = .InitSent pending prekey actualOneTime kem := by
  have sourceSelected := objects.beacons index
  rw [selected] at sourceSelected
  obtain ⟨self, found, related⟩ := sourceSelected
  have matched := related.phase
  cases stored : self.state <;> simp only [AdapterPublicWrapperState.Phase, stored, phase] at matched
  case InitSent actualPending prekey actualOneTime kem =>
    exact ⟨self, prekey, actualOneTime, kem, found, by rw [stored, matched.1]⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageCarrier

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageCarrier.active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageCarrier.active
