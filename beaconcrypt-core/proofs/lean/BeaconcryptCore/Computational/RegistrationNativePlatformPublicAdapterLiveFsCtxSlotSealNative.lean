-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealNormal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordBuildPrimitives

/-! The literal complete Word sealing handler normalizes without projecting its platform, primitive or shared-cache effects. The original executor retains every preparation failure and appends its unconditional chronological seal marker after the returned result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {I KemSK P E Reader Response : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [primitive : AdapterSealPrimitive.Operations]

/-- This is the actual native AEAD callback, retaining its complete reached Word state and detached refusal. -/
noncomputable def sourceAead
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (failure : primitive.Error) (input : RawCtxSourceSeal.AeadInput) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) AdapterSealNative.NativeReply := do
  let reply ← primitiveH setup codec (.inr (.inl input))
  pure (.ok (RegistrationNativePlatformSourceSeal.detached failure reply))

/-- The original request handler is exactly the full-state normalizer's dispatcher; platform result mapping commutes without losing its poststate. -/
theorem source_handler
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (query : (AdapterSealNative.Spec E).Domain) :
    sealHandlerH (n := n) (source := source) setup codec view failure allocation query =
      handler view (fun before capacity => platformWorkH (allocation before capacity))
        (sourceAead setup codec failure) query := by
  cases query with
  | reserve before capacity =>
      funext state
      change (platformWorkH (RegistrationNativePlatformSourceSeal.reserve allocation before capacity)).run state =
        (RegistrationNativePlatformSourceSeal.reserve
          (fun before capacity => platformWorkH (allocation before capacity)) before capacity).run state
      simp only [RegistrationNativePlatformSourceSeal.reserve, StateT.run_map]
      simp only [platformWorkH, StateT.run_map, simulateQ_map, Functor.map_map]
      dsimp only [nativeWorkH, StateT.run]
      simp only [Functor.map_map]
  | aead plaintext associated nonce key => rfl

/-- Under the existing conversion contract, the complete actual executor preserves all allocation and AEAD poststates in its exact normal form. -/
theorem source_execute
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (request : record_effects.AeadSealRequest) :
    simulateQ (sealHandlerH (n := n) (source := source) setup codec view failure allocation)
      (AdapterSealNative.execute E request) =
      RegistrationNativePlatformPublicAdapterInitialPayloadSeal.normal
        (fun before capacity => platformWorkH (allocation before capacity))
        (encrypt (sourceAead setup codec failure) request.key request.nonce)
        request.associated_data request.plaintext := by
  have dispatch : sealHandlerH (n := n) (source := source) setup codec view failure allocation =
      handler view (fun before capacity => platformWorkH (allocation before capacity))
        (sourceAead setup codec failure) := funext (source_handler setup codec view failure allocation)
  rw [dispatch, execute view converted]

/-- The actual callback keeps its unconditional post-executor seal marker, including every allocation failure, divergence, error and capacity refusal. -/
theorem source_sealing
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (request : record_effects.AeadSealRequest) :
    sealingH (n := n) (source := source) setup codec view failure allocation request = (do
      let result ← RegistrationNativePlatformPublicAdapterInitialPayloadSeal.normal
        (fun before capacity => platformWorkH (allocation before capacity))
        (encrypt (sourceAead setup codec failure) request.key request.nonce)
        request.associated_data request.plaintext
      recordKindH .seal false
      pure result) := by
  unfold sealingH
  rw [source_execute setup codec view converted]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.sourceAead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.sourceAead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_execute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_execute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_sealing

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.sourceAead includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.primitiveH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_sealing includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_execute,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH]
