-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelOriginalGate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceProbe
/-! The original production KDF response determines the next chain and message material used by the world-side gate. These identities use the actual source response and preserve equal-byte aliases without a run or occurrence condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt cellAt)
open RawCtxSourceChainHandles RawCtxSourceLineagePositions

/-- One production cell is exactly the source's decoded next chain and full material. -/
theorem production_parts (source : FixedHkdfSha512NoSaltSource) (input : RootOutput) :
    (RawCtxFreshChainCut.concreteChain (nextChain (RawCtxFullPreimageTester.production source input)),
      RawCtxFreshChainCut.concreteMaterial (material (RawCtxFullPreimageTester.production source input))) =
    RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response source.crypto
      (RawCtxChainSend.nativeRequest (RawCtxFreshChainCut.concreteChain input))) := by
  have same := RawCtxFreshChainCut.decoded_parts (RawCtxFullPreimageTester.production source input)
  unfold RawCtxFullPreimageTester.production at same
  have address : RawCtxKdfRequestTable.address
      (RawCtxChainSend.nativeRequest (RawCtxFreshChainCut.concreteChain input)) =
      FixedHkdfDomain.ratchet.address input.toList :=
    PqxdhLaterParentAlias.target_address input
  rw [← address, RawCtxKdfRequestTable.fullResponse_source] at same
  rw [address] at same
  exact same.symm

/-- The production chain at every depth is the same source inputAt chain. -/
theorem production_chain (source : FixedHkdfSha512NoSaltSource) (origin : Chain RatchetChain)
    (position : Nat) :
    RawCtxFreshChainCut.concreteChain
      (chainAt source (RawCtxSelectedQueryTrace.rootVector (chainOf source id origin)) [] position) =
      chainOf source id (inputAt origin position) := by
  induction position with
  | zero =>
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.concrete_rootVector _
  | succ position ih =>
    simp only [chainAt, List.getD_nil, inputAt, chainOf]
    have same := congrArg Prod.fst (production_parts source
      (chainAt source (RawCtxSelectedQueryTrace.rootVector (chainOf source id origin)) [] position))
    simpa only [ih] using same

/-- The target material key is exactly the head of the original forbidden list. -/
theorem production_key (source : FixedHkdfSha512NoSaltSource) (origin : Chain RatchetChain)
    (position : Nat) :
    RawCtxFreshChainCut.concreteChain ((material
      (cellAt source (RawCtxSelectedQueryTrace.rootVector (chainOf source id origin)) [] position)).1) =
      chainOf source id (.first (inputAt origin position)) := by
  simp only [cellAt, List.getD_nil, chainOf]
  have same := congrArg (fun reply => (⟨reply.2.key.bytes⟩ : RatchetChain))
    (production_parts source
      (chainAt source (RawCtxSelectedQueryTrace.rootVector (chainOf source id origin)) [] position))
  rw [production_chain] at same
  simpa only [RawCtxFreshChainCut.concreteMaterial, RawCtxFreshChainCut.concreteChain] using same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.production_parts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.production_parts
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.production_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.production_chain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.production_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.production_key
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
