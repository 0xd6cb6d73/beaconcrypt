-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordBuildInitial
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceSeal
/-! Dynamic first-record leaves preserve the actual native primitive/cache counters, shared hashing, allocation and sealing failure paths. Only the unread advanced kernel is opaque; every material, operand, writer request and original chronological record marker stays concrete and source-derived. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
section BuildPrimitives
variable {n : Nat} {I KemSK P E Reader Response : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)

/-- Actual first-record native operations retain the complete primitive counters and shared cache. -/
noncomputable def primitiveH : QueryImpl RawCtxMixedOwner.NativeSpec
    (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) := fun query =>
  worldWorkH fun before =>
    (fun result => (result.1, { before with primitive := result.2 })) <$>
      simulateQ coins ((PqxdhRecordLiftWorld.primitives setup codec query).run before.primitive)

/-- Original record callbacks and authentication share the same actual World hash cache. -/
noncomputable def sharedH : QueryImpl MldsaSharedNative.Spec
    (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl query => worldWorkH (effectsH (.inr (.hash query.2)))
  | .inr query => primitiveH setup codec query

/-- The unchanged callback program records its actual public kind after the original primitive reply. -/
noncomputable def recordCallbacksH : QueryImpl RegistrationRecordPrimitives.Spec
    (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) := fun query => do
  let reply ← simulateQ (sharedH setup codec) (RegistrationRecordPrimitives.callbacks setup.source query)
  recordKindH (RegistrationWorldAgreement.recordCall query) false
  pure reply

variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))

/-- The actual allocation and native AEAD leaves preserve detached failure and every reached platform effect. -/
noncomputable def sealHandlerH : QueryImpl (AdapterSealNative.Spec E)
    (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .reserve before capacity => platformWorkH (RegistrationNativePlatformSourceSeal.reserve allocation before capacity)
  | .aead plaintext associated nonce key => do
      let reply ← primitiveH setup codec (.inr (.inl
        (RegistrationNativePlatformSourceSeal.input view plaintext associated nonce key)))
      pure (.ok (RegistrationNativePlatformSourceSeal.detached failure reply))

/-- The original extracted sealing executor runs before the source seal marker, including failure and refusal. -/
noncomputable def sealingH (request : record_effects.AeadSealRequest) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM AdapterSealNative.Output) := do
  let reply ← simulateQ (sealHandlerH setup codec view failure allocation) (AdapterSealNative.execute E request)
  recordKindH .seal false
  pure reply

/-- The original CTX hash result keeps its actual reply and caller-owned erased transcript. -/
noncomputable def recordHashH (erased transcript : commitment.CommitmentTranscript) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) RegistrationNativePlatformCommitment.HashReply := do
  let reply ← recordCallbacksH setup codec (.hash transcript)
  pure (.ok (reply, erased))

end BuildPrimitives
#guard_full_output_values primitiveH includes [PqxdhRecordLiftWorld.primitives]
#guard_full_output_values recordCallbacksH includes [RegistrationRecordPrimitives.callbacks]
#guard_full_output_values sealingH includes [AdapterSealNative.execute, platformWorkH]
#guard_full_output_values recordHashH includes [recordCallbacksH]
#guard_full_output_values sealingH excludes [renderNative, renderKernel]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.primitiveH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.primitiveH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sharedH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sharedH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordCallbacksH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordCallbacksH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealHandlerH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealHandlerH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH
