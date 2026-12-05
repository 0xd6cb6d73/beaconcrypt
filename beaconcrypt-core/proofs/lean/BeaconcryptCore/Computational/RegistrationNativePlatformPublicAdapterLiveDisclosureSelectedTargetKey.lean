-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads
import BeaconcryptCore.Computational.RawCtxSelectedParentPrivatePatch
/-! The selected ordinary key is obtained from the actual source input's same complete production response. Its membership in protected material is derived from source KDF byte conversion, rather than supplied as a caller freshness premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedTargetKey
open BeaconcryptCore.Refinement
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RawCtxSelectedParentPrivatePatch (targetAddress)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness (Target blocked)
variable {source : RegistrationNativeMldsa.Source}

noncomputable def input (crypto : FixedHkdfSha512NoSaltSource) (target : Target source) : RootOutput :=
  RawCtxSelectedQueryTrace.rootVector (RawCtxSourceChainHandles.chainOf crypto id target.input)

noncomputable def output (crypto : FixedHkdfSha512NoSaltSource) (target : Target source) : FullOutput :=
  PqxdhJointKdf.productionStream crypto.crypto (targetAddress (input crypto target))

noncomputable def key (crypto : FixedHkdfSha512NoSaltSource) (target : Target source) : RootOutput :=
  (PqxdhOrderedChainHybrids.material (output crypto target)).1

/-- The same actual native input/address and complete source response determine the selected material, with no address injectivity or root/kernel premise. -/
theorem production_material (crypto : FixedHkdfSha512NoSaltSource) (target : Target source) :
    RawCtxSourceChainHandles.materialOf crypto id target.input =
      RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material (output crypto target)) := by
  have address : RawCtxKdfRequestTable.address (RawCtxChainSend.nativeRequest
      (RawCtxSourceChainHandles.chainOf crypto id target.input)) = targetAddress (input crypto target) :=
    (RawCtxSelectedParentPrivatePatch.address_eq (input crypto target)
      (RawCtxSourceChainHandles.chainOf crypto id target.input)).mpr rfl
  have decoded := congrArg Prod.snd (RawCtxFreshChainCut.decoded_parts (output crypto target))
  unfold output at decoded
  rw [← address, RawCtxKdfRequestTable.fullResponse_source] at decoded
  simpa only [RawCtxSourceChainHandles.materialOf, output, ← address] using decoded

/-- The selected key's protected-material membership follows internally from the literal complete production response and source lineage. -/
theorem production_key_forbidden (crypto : FixedHkdfSha512NoSaltSource) (target : Target source) :
    RawCtxFreshChainCut.concreteChain (key crypto target) ∈ blocked crypto target := by
  have actual := RawCtxLiveLineage.material_key_forbidden crypto id target.input
  rw [production_material] at actual
  exact actual


variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

/-- A stopped source read in the real production dictionary violates the actual target's protected material condition. Membership is derived from its complete source response internally. -/
theorem source_stopped {KemSK R : Type}
    (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views)
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (crypto : FixedHkdfSha512NoSaltSource) (target : Target source)
    (kind : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.Kind)
    (currentKernel : Option RawCtxSelectedMessageReveals.Kernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner objects =
      currentKernel.map (RawCtxSelectedMessageReveals.nativeKernel (key crypto target)))
    (rules : List (RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Timed
      (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Rule source KemSK)))
    (facts : List (RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Timed
      (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Value source KemSK)))
    (reads : List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK))
    (receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK)
    (present : receipt ∈ reads)
    (returned : receipt.reply = RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.request owner kind) objects)
    (stopped : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.emit
      (source := source) (KemSK := KemSK)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.reply kind currentKernel) = none) :
    ¬ RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Fresh crypto rules facts target reads :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.source_stopped view views owner objects
    (key crypto target) kind currentKernel selected crypto rules facts target reads receipt present returned
      (production_key_forbidden crypto target) stopped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedTargetKey

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedTargetKey.production_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedTargetKey.production_material

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedTargetKey.production_key_forbidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedTargetKey.production_key_forbidden

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedTargetKey.source_stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedTargetKey.source_stopped
