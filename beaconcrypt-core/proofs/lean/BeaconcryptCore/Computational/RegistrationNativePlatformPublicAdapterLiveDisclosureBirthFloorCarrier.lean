-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
/-! The maintained source Carrier identifies each Server peer kernel with its current native World kernel. Sending-counter lower bounds transport in both directions without choosing roots or interpreting key bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorCarrier
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RawCtxPositionedOwner (Positioned)
variable {n : Nat} {I KemSK R P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

open RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorBuild (SourceFloor)
open RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorWorld (WorldFloor)

/-- Every actual current source Server peer kernel inherits its native sending-counter lower bound. -/
theorem source_floor (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views setup.joint created credential current)
    (floor : Nat)
    (invariant : WorldFloor floor current.1.server.world.world.1) :
    SourceFloor views floor
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views setup.joint created credential current carrier).server := by
  intro identifier kernel selected
  have actual : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views (.serverPeer identifier)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views setup.joint created credential current carrier) = some kernel := selected
  have native := (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source
    view views setup.joint created credential current carrier (.serverPeer identifier)).symm.trans actual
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
      exact invariant server present identifier peer found

/-- Current source Server peer lower bounds also hold for the exact corresponding native World peer kernels. -/
theorem native_floor (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views setup.joint created credential current)
    (floor : Nat)
    (invariant : SourceFloor views floor
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views setup.joint created credential current carrier).server) :
    WorldFloor floor current.1.server.world.world.1 := by
  intro server present identifier peer selected
  apply invariant identifier peer.kernel
  change RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views (.serverPeer identifier)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views setup.joint created credential current carrier) = some peer.kernel
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source view views setup.joint created credential current carrier]
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, present, Option.bind_some, selected, Option.map_some]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorCarrier
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorCarrier.source_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorCarrier.source_floor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorCarrier.native_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorCarrier.native_floor
