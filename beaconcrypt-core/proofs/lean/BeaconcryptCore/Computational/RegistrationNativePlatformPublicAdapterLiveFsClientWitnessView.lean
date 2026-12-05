-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerViewSession
/-! The actual tested source snapshot has the same current kernel and privately captured birth metadata in its masked client view. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)

open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty Origin)
local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Snapshot)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (recordOwner)

noncomputable def viewSnapshot (snapshot : Snapshot (n := n) configuration created credential) : ClientSnapshot n source :=
  ⟨snapshot.scope,
    RegistrationNativeKemServerState.project
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.native configuration created credential snapshot),
    RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf configuration created credential snapshot.before
      (recordOwner snapshot.scope.handle)⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The current source record kernel is exactly the pool-free kernel of its masked client snapshot. -/
theorem kernel_view (snapshot : Snapshot (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel configuration created credential snapshot =
      clientKernel (viewSnapshot configuration created credential snapshot) := by
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source
    configuration.view configuration.views setup.joint created credential snapshot.before.1.1.1.1
      snapshot.before.1.1.2.base (recordOwner snapshot.scope.handle)
  change RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel configuration created credential snapshot =
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (recordOwner snapshot.scope.handle)
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.native configuration created credential snapshot) at actual
  rw [actual]
  unfold clientKernel viewSnapshot
  cases snapshot.scope.handle <;> rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Selecting a source birth and kernel is exactly selecting their pool-free client view. -/
theorem selected_view (snapshot : Snapshot (n := n) configuration created credential) :
    (fun found => (info snapshot.before.1.2 found.1, found.2)) <$>
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration created credential snapshot =
    ((clientKernel (viewSnapshot configuration created credential snapshot)).bind fun current =>
      (viewSnapshot configuration created credential snapshot).origin.map fun origin => (origin, current)) := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected
  rw [kernel_view]
  cases clientKernel (viewSnapshot configuration created credential snapshot) <;>
    simp [viewSnapshot, RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf, roots, Option.map_bind]
  simp only [Option.map_eq_bind, Function.comp_def]

#guard_full_output_values viewSnapshot includes [RegistrationNativeKemServerState.project,
  RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf]
#guard_full_output_values kernel_view includes [RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source]
#guard_full_output_values selected_view includes [kernel_view]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView.viewSnapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView.viewSnapshot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView.kernel_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView.kernel_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView.selected_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView.selected_view
