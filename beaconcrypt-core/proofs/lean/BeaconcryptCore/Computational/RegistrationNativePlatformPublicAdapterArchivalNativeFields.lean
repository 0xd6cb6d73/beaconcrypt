-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
/-! The normalized archival field projection follows the maintained actual-source carrier. These local equalities identify actual owned Ed seeds and phase-live DH scalars; they do not supply a whole-run equality or an archival secrecy assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeFields
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal Entry Address ClassicalSecret disclose scalar)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type} {source : RegistrationNativeMldsa.Source}

/-- A native boundary discloses only an owner's identity and its currently present classical DH fields. -/
def beaconFields (pool : PqxdhLiveKemBirth.Pool KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) : Archive :=
  [(.beaconIdentity index, .identity owner.identitySeed)] ++
    scalar (.beaconPrekey index) (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret pool .prekey owner) ++
    scalar (.beaconOneTime index) (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret pool .oneTime owner)

omit platform in
/-- Actual owned source fields have the exact native values; no lookup by equal public key is used. -/
theorem beaconFields_source (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (joint : PqxdhJointIdentity.Primitives) (pool : PqxdhLiveKemBirth.Pool KemSK) (index : Nat)
    (stored : beaconcrypt_public_wrapper.beacon.Beacon) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (world : Option PqxdhRecordLiftBeacon.Phase)
    (related : AdapterPublicWrapperState.Beacon view joint pool stored owner world) :
    RegistrationNativePlatformPublicAdapterArchivalCapture.beaconFields view index stored = beaconFields pool index owner := by
  rw [RegistrationNativePlatformPublicAdapterArchivalCapture.beaconFields, beaconFields, related.identitySecret,
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phase_secret view pool owner stored.state world related.phase .prekey,
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phase_secret view pool owner stored.state world related.phase .oneTime]

/-- One complete native boundary enumeration uses exactly the maintained logical owner addresses. -/
def fields (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (current : RegistrationNativeExperiment.State n KemSK source) : Archive :=
  [(.serverIdentity, .identity created.seed)] ++
    (List.range current.beacons.length).flatMap (fun index =>
      match current.beacons[index]? with
      | none => []
      | some owner => beaconFields current.pool index owner)
/-- The maintained source carrier derives the exact full classical boundary projection, including owner enumeration and actual Server seed. -/
theorem fields_source (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (joint : PqxdhJointIdentity.Primitives) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views joint created credential current) :
    RegistrationNativePlatformPublicAdapterArchivalCapture.fields view
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views joint created credential current carrier) =
      fields created current.1 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalCapture.fields,
    RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects,
    RegistrationNativePlatformPublicAdapterSourceRuntime.objects, RegistrationNativePlatformPublicAdapterStore.erase, fields]
  rw [carrier.ownerCount, carrier.server.identity.secret]
  apply congrArg (List.append [(Address.serverIdentity, ClassicalSecret.identity created.seed)])
  apply congrArg (fun callback : Nat → Archive => (List.range current.1.beacons.length).flatMap callback)
  funext index
  have table := carrier.beacons index
  cases selected : current.1.beacons[index]? with
  | none =>
      have absent : carrier.objects.beacons index = none := by simpa only [selected] using table
      simp only [absent]
  | some owner =>
      obtain ⟨stored, present, related⟩ := by simpa only [selected] using table
      simp only [present]
      exact beaconFields_source view joint current.1.pool index stored owner _ related

/-- The normalized public boundary has exactly those internally related native classical fields. -/
theorem disclose_fields_source (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (joint : PqxdhJointIdentity.Primitives) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views joint created credential current) :
    disclose (RegistrationNativePlatformPublicAdapterArchivalCapture.fields view
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views joint created credential current carrier)) =
      disclose (fields created current.1) :=
  congrArg disclose (fields_source view views joint created credential current carrier)

/-- The native boundary retains the actual accept-generator observation, without rereading any old KEM or key pool. -/
def ephemeral (current : RegistrationNativeExperiment.State n KemSK source) : Archive :=
  RegistrationNativePlatformPublicAdapterArchivalCapture.ephemeral (RegistrationNativePlatformSdkReification.backend current)

/-- Source and native ephemeral observations are the same actual backend coordinate under the maintained carrier. -/
theorem ephemeral_source (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (joint : PqxdhJointIdentity.Primitives) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views joint created credential current) :
    RegistrationNativePlatformPublicAdapterArchivalCapture.ephemeral
      (RegistrationNativePlatformPublicAdapterStore.erase carrier.objects).backend.1 = ephemeral current.1 :=
  congrArg (fun result => RegistrationNativePlatformPublicAdapterArchivalCapture.ephemeral result.1) carrier.backend

/-- A normalized reached native boundary contains only its classical current fields and actual accept-generator observation. -/
def boundary (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (current : RegistrationNativeExperiment.State n KemSK source) : Reveal :=
  disclose (fields created current ++ ephemeral current)

/-- The complete normalized source boundary is derived internally from its native carrier, without a whole-client correspondence premise. -/
theorem boundary_source (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (joint : PqxdhJointIdentity.Primitives) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views joint created credential current) :
    disclose (RegistrationNativePlatformPublicAdapterArchivalCapture.fields view
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views joint created credential current carrier) ++
      RegistrationNativePlatformPublicAdapterArchivalCapture.ephemeral
        (RegistrationNativePlatformPublicAdapterStore.erase carrier.objects).backend.1) = boundary created current.1 := by
  rw [fields_source view views joint created credential current carrier,
    ephemeral_source view views joint created credential current carrier]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeFields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeFields.beaconFields_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeFields.beaconFields_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeFields.disclose_fields_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeFields.disclose_fields_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeFields.ephemeral_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeFields.ephemeral_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeFields.boundary_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeFields.boundary_source
