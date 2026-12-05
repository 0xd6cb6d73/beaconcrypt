-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
/-! Every established source stream is covered by an actual private root receipt. Coverage and root-relative material positions are separate invariants; the zero default used to totalize an absent table slot never grants it coverage. -/open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RawCtxPositionedOwner (Positioned)
variable {n : Nat} {I KemSK R P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]


open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Origin State)
private def zero : RatchetChain := ⟨Std.Array.repeat 32#usize 0#u8⟩
noncomputable def origins (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State) : RecordOwner → RatchetChain × RatchetChain :=
  fun owner => match shadow.roots owner with
    | none => (zero, zero)
    | some origin => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins source origin.birth

def CoveredObjects (views : AdapterPublicWrapperStorage.Views) (allowed : RecordOwner → Prop)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) : Prop :=
  ∀ owner current, RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner objects = some current → allowed owner

def RecordedObjects (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (views : AdapterPublicWrapperStorage.Views)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) : Prop :=
  CoveredObjects views (fun owner => ∃ origin, shadow.roots owner = some origin) objects ∧
  RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier.PositionedObjects source.crypto views (origins source shadow) objects

def RecordedWorld (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (before : PqxdhRecordLiftWorld.State n) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage.CoveredWorld
    (fun identifier => ∃ origin, shadow.roots (.serverPeer identifier) = some origin)
    (fun owner => ∃ origin, shadow.roots (.beacon owner) = some origin) before ∧
  RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.PositionedWorld setup
    (fun identifier => origins setup.source shadow (.serverPeer identifier))
    (fun owner => origins setup.source shadow (.beacon owner)) before

/-- A real source kernel always has an actual recorded birth and the positions of that birth; totalization of missing table entries cannot supply a witness. -/
theorem lookup (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (views : AdapterPublicWrapperStorage.Views)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (invariant : RecordedObjects source views shadow objects) (owner : RecordOwner) (kernel : ConcreteRatchetKernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner objects = some kernel) :
    ∃ origin, shadow.roots owner = some origin ∧
      Positioned source.crypto
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins source origin.birth).1
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins source origin.birth).2 kernel := by
  obtain ⟨origin, recorded⟩ := invariant.1 owner kernel selected
  refine ⟨origin, recorded, ?_⟩
  simpa only [origins, recorded] using invariant.2 owner kernel selected

omit material platform ed in
/-- Assigning an actual birth changes the root-relative pair only at the same owner slot. -/
theorem origins_update (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (owner : RecordOwner) (origin : Origin) :
    origins source {shadow with roots := Function.update shadow.roots owner (some origin)} =
      Function.update (origins source shadow) owner
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins source origin.birth) := by
  classical
  funext other
  by_cases same : other = owner
  · subst other
    simp only [origins, Function.update_self]
  · simp only [origins, Function.update_of_ne same]


theorem source_coverage (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views setup.joint created credential current)
    (allowed : RecordOwner → Prop)
    (invariant : RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage.CoveredWorld
      (fun identifier => allowed (.serverPeer identifier)) (fun owner => allowed (.beacon owner)) current.1.server.world.world.1) :
    CoveredObjects views allowed
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views setup.joint created credential current carrier) := by
  intro owner kernel selected
  have native : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner current.1 = some kernel :=
    (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source
      view views setup.joint created credential current carrier owner).symm.trans selected
  cases owner with
  | serverPeer identifier =>
    cases present : current.1.server.world.world.1.server with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, present] at native
    | some server =>
      cases found : server.records.server.peers identifier with
      | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, present, found] at native
      | some peer =>
        exact invariant.1 server present identifier peer found
  | beacon index =>
    cases found : current.1.beacons[index]? with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, found] at native
    | some owner =>
      have indexed := carrier.indexed index owner found
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, found, Option.bind_some, indexed] at native
      cases phase : current.1.server.world.world.1.owners[index]? with
      | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel, phase] at native
      | some actual =>
        cases actual with
        | inactive tag => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel, phase] at native
        | established shell currentKernel =>
          exact invariant.2 index shell currentKernel phase


theorem native_coverage (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views setup.joint created credential current)
    (allowed : RecordOwner → Prop)
    (positioned : CoveredObjects views allowed
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views setup.joint created credential current carrier)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage.CoveredWorld
      (fun identifier => allowed (.serverPeer identifier)) (fun owner => allowed (.beacon owner)) current.1.server.world.world.1 := by
  constructor
  · intro server present identifier peer selected
    apply positioned (.serverPeer identifier) peer.kernel
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source view views setup.joint created credential current carrier]
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, present, Option.bind_some, selected, Option.map_some]
  · intro index shell kernel phase
    cases found : current.1.beacons[index]? with
    | none =>
      have outside : current.1.server.world.world.1.owners.length ≤ index := by
        rw [carrier.allocated]
        exact List.getElem?_eq_none_iff.mp found
      have absent : current.1.server.world.world.1.owners[index]? = none := List.getElem?_eq_none_iff.mpr outside
      rw [absent] at phase
      cases phase
    | some owner =>
      apply positioned (.beacon index) kernel
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source view views setup.joint created credential current carrier]
      have indexed := carrier.indexed index owner found
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, found, Option.bind_some, indexed,
        RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel, phase]

/-- The internally maintained Carrier transports actual root coverage and positions together to literal source objects. -/
theorem source_recorded (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views setup.joint created credential current)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (invariant : RecordedWorld setup shadow current.1.server.world.world.1) :
    RecordedObjects setup.source views shadow
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views setup.joint created credential current carrier) :=
  ⟨source_coverage setup view views created credential current carrier (fun owner => ∃ origin, shadow.roots owner = some origin) invariant.1,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier.source_positions setup view views created credential current carrier
      (origins setup.source shadow) invariant.2⟩

/-- Source root receipts and source positions determine the same complete native World invariant. -/
theorem native_recorded (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views setup.joint created credential current)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (invariant : RecordedObjects setup.source views shadow
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views setup.joint created credential current carrier)) :
    RecordedWorld setup shadow current.1.server.world.world.1 :=
  ⟨native_coverage setup view views created credential current carrier (fun owner => ∃ origin, shadow.roots owner = some origin) invariant.1,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier.native_positions setup view views created credential current carrier
      (origins setup.source shadow) invariant.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.source_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.source_coverage
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.native_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.native_coverage
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.lookup
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.origins_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.origins_update
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.source_recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.source_recorded
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.native_recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.native_recorded
