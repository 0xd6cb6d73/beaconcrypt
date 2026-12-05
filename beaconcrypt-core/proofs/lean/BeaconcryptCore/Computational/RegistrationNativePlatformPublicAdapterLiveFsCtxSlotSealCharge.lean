-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealWorld

/-! The literal full-Word native AEAD is a deterministic sealing-category charge with its exact optional detached reply. These source-side equations retain every surrounding native, platform, provider and historical coordinate before the separate commitment hash and markers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {I KemSK P Reader Response : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [primitive : AdapterSealPrimitive.Operations]

/-- The source-only poststate adds exactly one native sealing call and retains every complete surrounding coordinate. -/
def charged (before : StateH n source P KemSK) : StateH n source P KemSK :=
  let world := before.1.1.server.world.world
  let reached := {world with primitive :=
    ({world.primitive.1 with native := Function.update world.primitive.1.native RawCtxMixedOwner.CallKind.sealing (world.primitive.1.native .sealing + 1)}, world.primitive.2)}
  (({before.1.1 with server := {before.1.1.server with world :=
    {before.1.1.server.world with world := reached}}}, before.1.2), before.2)

/-- The actual native AEAD performs no extra draw or hash and preserves its exact full poststate, including ordinary detached refusal. -/
theorem source_aead_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (failure : primitive.Error) (input : RawCtxSourceSeal.AeadInput) (before : StateH n source P KemSK) :
    (sourceAead setup codec failure input).run before =
      pure (.ok (RegistrationNativePlatformSourceSeal.detached failure
        (some (setup.source.crypto.aeadSeal input.key input.nonce input.associatedData input.plaintext))), charged before) := by
  rw [sourceAead, StateT.run_bind]
  simp only [primitiveH, worldWorkH, nativeWorkH, StateT.run]
  have native := native_sealing_run setup codec input before.1.1.server.world.world.primitive
  dsimp only [StateT.run] at native
  rw [native]
  simp only [simulateQ_pure, map_pure, pure_bind]
  rfl

/-- The normalized converted leaf retains the exact source ciphertext conversion and complete native sealing charge before any hash or marker. -/
theorem source_encrypt_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (failure : primitive.Error) (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (plaintext : Slice U8) (associated : Std.Array U8 151#usize) (before : StateH n source P KemSK) :
    (encrypt (sourceAead setup codec failure) key nonce plaintext associated).run before =
      pure (AdapterSealNative.finish (.ok (RegistrationNativePlatformSourceSeal.detached failure
        (some (setup.source.crypto.aeadSeal (PqxdhRefinement.absBytes key) (PqxdhRefinement.absBytes nonce)
          (PqxdhRefinement.absBytes associated) (TranscriptAuthParts.absSlice plaintext))))), charged before) := by
  rw [encrypt, StateT.run_map, source_aead_run]
  simp only [map_pure]


/-- Original ciphertext admission supplies the exact native byte reply while retaining the whole actual sealing poststate. -/
theorem source_encrypt_typed
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (failure : primitive.Error) (pending : registration.ServerRecordAead) (plaintext : Slice U8)
    (fits : (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base setup.source pending plaintext).1.length ≤ Usize.max)
    (before : StateH n source P KemSK) :
    (encrypt (sourceAead setup codec failure) pending.pending.seal.material.key.bytes
      pending.pending.seal.material.nonce.bytes plaintext pending.pending.seal.context.associated_data).run before =
      pure (.ok (.Some
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.bodySlice
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base setup.source pending plaintext).1 fits,
         RegistrationNativePlatformPublicAdapterInitialPayloadCtx.tagArray
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base setup.source pending plaintext).2
          (setup.source.crypto.aeadSeal_tag_length _ _ _ _))), charged before) := by
  have typed := RegistrationNativePlatformPublicAdapterInitialPayloadCtx.encrypt_typed
    (m := Id) setup.source failure pending plaintext fits
  change AdapterSealNative.finish (.ok (RegistrationNativePlatformSourceSeal.detached failure
    (some (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base setup.source pending plaintext)))) = _ at typed
  rw [source_encrypt_run]
  exact congrArg (fun result => (pure (result, charged before) :
    OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + unifSpec) _)) typed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.charged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.charged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_aead_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_aead_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_encrypt_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_encrypt_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_encrypt_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_encrypt_typed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_aead_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_sealing_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_encrypt_typed includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_encrypt_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.encrypt_typed]
