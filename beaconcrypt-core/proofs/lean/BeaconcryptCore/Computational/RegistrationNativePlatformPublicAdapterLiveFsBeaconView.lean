-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsFinishFresh
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Every successful actual Finish installs exactly the root selected from its own privately observed root reply. Arbitrary earlier collector records do not affect selection, and every rejected Finish leaves the prior table intact. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconView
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

open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame (rootsOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide (newObs)

/-- The complete original Finish callback updates the private client root table solely from its ordinary success reply and its own actual fixed-root observation. -/
theorem finish_step (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (index : Nat) (input : Slice U8) (reply : Option Pqxdh.Bytes)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.finish index input)))).run before)) :
    rootsOf configuration created credential after = finishUpdate index reply (newObs before.2.2 after.2.2)
      (rootsOf configuration created credential before) := by
  cases reply with
  | none =>
    exact RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.finish_none
      configuration created credential correct before after index input supported
  | some application =>
    obtain ⟨origin, installed, ⟨initial, completed, kind⟩, present⟩ :=
      RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsFinishFresh.fresh_birth
        configuration created credential correct before after index input application supported
    have picked := lastFixed_unique (newObs before.2.2 after.2.2) origin.birth.root
      (RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsFinishFresh.fresh_length
        configuration created credential correct before after index input application supported) present
    simp only [finishUpdate, picked, Option.map_some]
    funext owner
    by_cases chosen : owner = .beacon index
    · subst owner
      simp only [rootsOf, roots, installed, Function.update_self, Option.map_some]
      simp only [info, kind, kindOf]
    · simp only [rootsOf, roots, installed, Function.update_of_ne chosen]
      cases selected : (scan before.1.2 empty).roots owner with
      | none => rfl
      | some old =>
        simp only [Option.map_some]
        exact congrArg some (RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.info_preserved
          configuration created credential correct (.inl (.inr (.finish index input))) before after (some application)
            owner old selected supported)

#guard_full_output_values finish_step includes [
  RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsFinishFresh.fresh_birth,
  RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsFinishFresh.fresh_length,
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconBirth.joint,
  RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsCollectorPrefix.annotated_low_reset,
  RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.info_preserved]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconView.finish_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconView.finish_step
