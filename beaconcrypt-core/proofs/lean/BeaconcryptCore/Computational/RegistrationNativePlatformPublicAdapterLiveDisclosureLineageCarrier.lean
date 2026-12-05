-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RawCtxPositionedOwner (Positioned)
variable {n : Nat} {I KemSK R P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

def PositionedObjects (crypto : Pqxdh.Crypto) (views : AdapterPublicWrapperStorage.Views)
    (origins : RecordOwner → RatchetChain × RatchetChain)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) : Prop :=
  ∀ owner current, RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner objects = some current →
    Positioned crypto (origins owner).1 (origins owner).2 current

/-- Every actual current source kernel has its same source-root material positions under the internally maintained Carrier and World invariant. -/
theorem source_positions (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views setup.joint created credential current)
    (origins : RecordOwner → RatchetChain × RatchetChain)
    (invariant : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.PositionedWorld setup
      (fun identifier => origins (.serverPeer identifier)) (fun owner => origins (.beacon owner)) current.1.server.world.world.1) :
    PositionedObjects setup.source.crypto views origins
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
        have same : peer.kernel = kernel := by
          simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, present,
            Option.bind_some, found, Option.map_some, Option.some.injEq] using native
        rw [← same]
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
          have same : currentKernel = kernel := by
            simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel, phase, Option.some.injEq] using native
          rw [← same]
          exact invariant.2 index shell currentKernel phase

/-- Literal source positions also determine the corresponding native World positions; every established Beacon slot is covered by the existing allocation invariant. -/
theorem native_positions (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views setup.joint created credential current)
    (origins : RecordOwner → RatchetChain × RatchetChain)
    (positioned : PositionedObjects setup.source.crypto views origins
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views setup.joint created credential current carrier)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.PositionedWorld setup
      (fun identifier => origins (.serverPeer identifier)) (fun owner => origins (.beacon owner)) current.1.server.world.world.1 := by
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

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier.source_positions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier.source_positions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier.native_positions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier.native_positions
