-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBundleFields
/-! The actual Server frontend image retains its full control, pin, consumed IDs and session roster. Masks and fresh Beacon commits preserve this image while keeping every reached World, provider, permanent receipt and private root coordinate in the actual full state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The existing complete frontend projection keeps all four Server ownership coordinates. -/
def frontendImage (before : StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State := frontendPartH before.1.1.server

/-- The original current uniform mask leaves the complete frontend image unchanged. -/
theorem image_mask (before : StateH n source P KemSK) :
    frontendImage ((maskNativeH before.1.1, before.1.2), before.2) = frontendImage before := rfl

/-- The actual fresh Beacon rejoin preserves the reached Server frontend rather than restoring an earlier one. -/
theorem image_rejoin (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (reached : StateH n source P KemSK) :
    frontendImage (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH owners env reached) =
      frontendImage reached := rfl


private theorem mapped_image {A Value : Type}
    {work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + unifSpec) A}
    {finish : A → Value × StateH n source P KemSK}
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support (finish <$> work))
    (preserves : ∀ actual, frontendImage (finish actual).2 = frontendImage before) :
    frontendImage result.2 = frontendImage before := by
  obtain ⟨actual, _member, same⟩ := OracleComp.mem_support_map_peel finish work supported
  exact (congrArg (fun point => frontendImage point.2) same).trans (preserves actual)

/-- Every actual ordinary backend outcome retains all Server frontend fields while preserving its reached auxiliary/native effects. -/
theorem primitive_image {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : StateH n source P KemSK)
    (result : RegistrationNativeKemInterface.OtherSpec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((primitiveOtherH setup checks representation seed query).run before)) :
    frontendImage result.2 = frontendImage before := by
  simp only [primitiveOtherH, finishNativeH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨reached, _reachedSupport, rfl⟩ := supported
  rfl


/-- Actual World work keeps every frontend ownership coordinate, including all failure and stateful World outcomes. -/
theorem world_image {Value : Type}
    (work : StateT (WorldH n) (OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + unifSpec)) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((worldWorkH work).run before)) :
    frontendImage result.2 = frontendImage before :=
  mapped_image before result
    (by simpa only [worldWorkH, nativeWorkH, StateT.run, Functor.map_map] using supported)
    (fun _ => rfl)


/-- Private KEM provider work preserves the full frontend while retaining every actual provider outcome and poststate. -/
theorem provider_image {Value : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((providerWorkH work).run before)) :
    frontendImage result.2 = frontendImage before :=
  mapped_image before result (by simpa only [providerWorkH, StateT.run] using supported) (fun _ => rfl)


/-- Every actual platform outcome retains the complete frontend while preserving its actual returned platform state. -/
theorem platform_image {Value : Type} (work : StateT P ProbComp Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((platformWorkH work).run before)) :
    frontendImage result.2 = frontendImage before :=
  mapped_image before result
    (by simpa only [platformWorkH, nativeWorkH, StateT.run, Functor.map_map] using supported)
    (fun _ => rfl)


/-- The actual post-call mask preserves the frontend image already established by its actual body support. -/
theorem finish_native_image {Value : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (frame : ∀ actual ∈ support (work.run before), frontendImage actual.2 = frontendImage before)
    (supported : result ∈ support ((finishNativeH work).run before)) :
    frontendImage result.2 = frontendImage before := by
  simp only [finishNativeH, StateT.run, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact (image_mask actual.2).trans (frame actual member)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontendImage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontendImage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.image_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.image_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.image_rejoin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.image_rejoin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.provider_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.provider_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_native_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_native_image
