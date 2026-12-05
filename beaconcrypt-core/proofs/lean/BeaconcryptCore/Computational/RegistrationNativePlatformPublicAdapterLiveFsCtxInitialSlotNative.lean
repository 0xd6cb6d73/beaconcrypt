-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing
/-! The actual native first-record detached seal and mutable commitment callback factor into typed CTX after the unchanged source prefix allocation. Only the existing native conversion and AEAD output-length contracts are used. Selected nonce refusal is a separate stopping comparison. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative
open BeaconcryptCore.Refinement
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending (Pending native)
open RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate (nativeResponse)
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (rust)
variable {K E : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
/-- The private native key getter is exactly the interpreter's selected-or-known material key. -/
theorem key_source (interpret : K → ratchet.concrete.ConcreteRatchetKernel)
    (key : PqxdhSecretInputKdf.RootOutput) (value : Pending K) :
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key (native interpret key value) =
      RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownKey
        (RawCtxSelectedMessageKey.interpret key value.material) := rfl

/-- The private native nonce getter retains the same source material nonce. -/
theorem nonce_source (interpret : K → ratchet.concrete.ConcreteRatchetKernel)
    (key : PqxdhSecretInputKdf.RootOutput) (value : Pending K) :
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce (native interpret key value) =
      RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce
        (RawCtxSelectedMessageKey.interpret key value.material) := rfl

/-- Public CTX metadata never depends on material or advanced-kernel interpretation. -/
theorem context_source (interpret : K → ratchet.concrete.ConcreteRatchetKernel)
    (key : PqxdhSecretInputKdf.RootOutput) (value : Pending K) :
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context (native interpret key value) =
      RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value := rfl

/-- Hidden source key restoration is pointwise, with no distinct-byte or freshness premise. -/
theorem hidden_key (key : PqxdhSecretInputKdf.RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownKey
      (RawCtxSelectedMessageKey.interpret key (.hidden nonce)) = key := by
  apply List.Vector.toList_injective
  simp [RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownKey,
    RawCtxSelectedMessageKey.interpret, RawCtxFreshChainCut.concreteMaterial,
    PqxdhRefinement.absBytes, List.map_map, Function.comp_def]

/-- The selected nonce is retained exactly through the native source conversion. -/
theorem hidden_nonce (key : PqxdhSecretInputKdf.RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce
      (RawCtxSelectedMessageKey.interpret key (.hidden nonce)) = nonce := by
  apply List.Vector.toList_injective
  simp [RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce,
    RawCtxSelectedMessageKey.interpret, RawCtxFreshChainCut.concreteMaterial,
    PqxdhRefinement.absBytes, List.map_map, Function.comp_def]

variable [primitive : AdapterSealPrimitive.Operations]

/-- The complete actual unchecked seal/hash/writer callback has the opaque writer suffix, with every actual allocation and Rust outcome retained. -/
theorem fromAead_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (allocation : alloc.vec.Vec U8 → Usize → m (RustM (core.result.Result Unit E)))
    (hash : QueryImpl CtxRO m) (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (key : PqxdhSecretInputKdf.RootOutput) (value : Pending K) :
    RegistrationNativePlatformSourceRecord.fromAeadWithHash
      (RegistrationNativePlatformSourceSealLower.sealing source view failure allocation)
      (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback hash erased) writer (native interpret key value) =
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.prepare allocation value.state.candidate.previous_state
      (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext value.context)
      (fun plaintext => do
        let record ← simulateQ hash (ctxSeal source.crypto
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key (native interpret key value))
          ⟨RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce (native interpret key value),
            RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value, TranscriptAuthParts.absSlice plaintext⟩)
        rust (nativeResponse interpret) <$>
          RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer value record) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromAead_ctx source view converted failure length]
  apply congrArg (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.prepare allocation value.state.candidate.previous_state
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext value.context))
  funext plaintext
  apply bind_congr
  intro record
  exact RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program_source writer interpret key value record

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.key_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.key_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.nonce_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.nonce_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.context_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.context_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.hidden_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.hidden_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.hidden_nonce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.hidden_nonce

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.fromAead_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.fromAead_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.fromAead_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromAead_ctx, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program_source]
