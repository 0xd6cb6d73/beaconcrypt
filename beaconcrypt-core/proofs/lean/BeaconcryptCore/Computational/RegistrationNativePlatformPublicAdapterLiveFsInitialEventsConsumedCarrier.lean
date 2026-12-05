-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumedWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
/-! The maintained actual source carrier transports current root-relative World positions to the literal current source Objects. Native Beacon world addresses are derived internally from the existing allocation invariant, rather than identified with public indices by an extra assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)

variable {n : Nat} {I KemSK R P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

/-- Internal source-side property for Beacon receivers only. -/
def BeaconObjects (crypto : Pqxdh.Crypto) (views : AdapterPublicWrapperStorage.Views)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) : Prop :=
  ∀ (index : Nat) (current : ConcreteRatchetKernel),
    RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views (.beacon index) objects = some current →
      ∃ sendOrigin receiveOrigin, FirstConsumed crypto sendOrigin receiveOrigin current

theorem carrier_source_consumed (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views setup.joint created credential current)
    (invariant : BeaconWorld setup.source.crypto current.1.server.world.world.1) :
    BeaconObjects setup.source.crypto views
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views setup.joint created credential current carrier) := by
  intro index kernel selected
  have native : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (.beacon index) current.1 = some kernel :=
    (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source
      view views setup.joint created credential current carrier (.beacon index)).symm.trans selected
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
        have same : currentKernel = kernel := by
          simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel, phase, Option.some.injEq] using native
        rw [← same]
        exact invariant index shell currentKernel phase

theorem carrier_native_consumed (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views setup.joint created credential current)
    (positioned : BeaconObjects setup.source.crypto views
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views setup.joint created credential current carrier)) :
    BeaconWorld setup.source.crypto current.1.server.world.world.1 := by
  intro index shell kernel phase
  cases found : current.1.beacons[index]? with
  | none =>
    have outside : current.1.server.world.world.1.owners.length ≤ index := by
      rw [carrier.allocated]
      exact List.getElem?_eq_none_iff.mp found
    have absent : current.1.server.world.world.1.owners[index]? = none := List.getElem?_eq_none_iff.mpr outside
    rw [absent] at phase
    cases phase
  | some owner =>
    apply positioned index kernel
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source view views setup.joint created credential current carrier]
    have indexed := carrier.indexed index owner found
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, found, Option.bind_some, indexed,
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel, phase]


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.BeaconObjects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.BeaconObjects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.carrier_source_consumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.carrier_source_consumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.carrier_native_consumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.carrier_native_consumed
