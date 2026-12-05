-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconRootBirth
/-! The private client birth table retains immutable source birth metadata through actual callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame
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

noncomputable def rootsOf (before : Joint) : ClientRoots := roots before.1.2

/-- Every actual callback retains each old birth's original Build-session metadata. -/
theorem info_preserved (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Joint) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) (origin : Origin)
    (selected : (scan before.1.2 empty).roots owner = some origin)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    info after.1.2 origin = info before.1.2 origin := by
  have retained := RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerAuthenticationOrigins.query_retained
    configuration created credential correct query before after reply origin.callback
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageClockBounds.captured_before before.1.2 owner origin selected) supported
  simp only [info, retained]

/-- A callback that preserves source births also preserves their full client metadata. -/
theorem roots_frame (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Joint) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (same : (scan after.1.2 empty).roots = (scan before.1.2 empty).roots)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    rootsOf configuration created credential after = rootsOf configuration created credential before := by
  funext owner
  simp only [rootsOf, roots, same]
  cases selected : (scan before.1.2 empty).roots owner with
  | none => rfl
  | some origin =>
    simp only [Option.map_some]
    exact congrArg some (info_preserved configuration created credential correct query before after reply owner origin selected supported)

/-- Every actual non-birth callback retains the complete private client root table. -/
theorem quiet_step (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet query)
    (before after : Joint) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    rootsOf configuration created credential after = rootsOf configuration created credential before := by
  apply roots_frame configuration created credential correct query before after reply _ supported
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.roots_step
    configuration created credential query quiet before.1 after.1 reply empty
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support
        configuration created credential correct query before after reply supported).1

/-- A failed actual Finish leaves both source roots and all client session metadata unchanged. -/
theorem finish_none (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (index : Nat) (input : Slice U8)
    (supported : (none, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.finish index input)))).run before)) :
    rootsOf configuration created credential after = rootsOf configuration created credential before := by
  apply roots_frame configuration created credential correct (.inl (.inr (.finish index input))) before after none _ supported
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFrame.finish_none
    configuration created credential correct before after index input empty supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.info_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.info_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.roots_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.roots_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.quiet_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.quiet_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.finish_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.finish_none
