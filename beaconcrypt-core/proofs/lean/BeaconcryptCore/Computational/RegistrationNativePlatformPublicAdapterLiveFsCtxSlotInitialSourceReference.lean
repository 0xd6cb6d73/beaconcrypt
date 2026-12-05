-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialSealSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealPrepare
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate

/-! The complete native first-record reference is the literal original fallible callback, not a projection of its counters or reached state. Only the existing key/nonce conversion and AEAD-length contracts normalize actual allocation, one native seal/hash and the consumed-record writer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E I Reader Response : Type} {base : OracleSpec I}

private theorem pending_key (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) :
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native interpret key value) = materialKey value.material key := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.key_source]
  cases selected : value.material with
  | hidden nonce => exact RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.hidden_key key nonce
  | known material => rfl

private theorem pending_input (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) (plaintext : Slice U8) :
    (⟨RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native interpret key value),
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native interpret key value),
      TranscriptAuthParts.absSlice plaintext⟩ : CtxSealInput) =
      materialSealInput value.material (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
        (TranscriptAuthParts.absSlice plaintext) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.nonce_source,
    RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.context_source]
  cases selected : value.material with
  | hidden nonce =>
      rw [RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.hidden_nonce]
      rfl
  | known material => rfl

/-- Full original prefix allocation reaches its actual P, then continues through the single counted native seal/hash and original writer; every failed preparation keeps its source marker. -/
noncomputable def nativePreparation
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM RegistrationServerRecordExecutor.Result) :=
  NativeSeal.sourcePrepare (fun bytes capacity =>
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH (allocation bytes capacity))
    value.state.candidate.previous_state
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext value.context)
    (nativeSealing setup codec writer interpret key value)

variable [primitive : AdapterSealPrimitive.Operations]

/-- The literal original full-Word source callback equals this reference under only its original conversion and AEAD-length contracts, including every allocator/Rust/refusal branch. -/
theorem native_from_aead
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) :
    RegistrationNativePlatformSourceRecord.fromAeadWithHash
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH setup codec view failure allocation)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH setup codec erased)
      (nativeWriter writer) (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native interpret key value) =
      nativePreparation (n := n) (source := source) setup codec allocation writer interpret key value := by
  rw [NativeSeal.source_from_aead setup codec view converted failure length allocation erased]
  unfold nativePreparation nativeSealing
  apply congrArg (NativeSeal.sourcePrepare (fun bytes capacity =>
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH (allocation bytes capacity))
    value.state.candidate.previous_state
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext value.context))
  funext plaintext
  rw [pending_key, pending_input]

/-- Source-only pending restoration retains every public field and the complete supplied opaque advanced kernel while interpreting only the consumed material. -/
def sourcePending {L : Type} (project : K → L) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) :
    RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending L :=
  ⟨value.state, project value.kernel, value.context, value.logical, value.sequence,
    RawCtxSelectedMessageKey.interpret key value.material⟩

/-- The actual private-payload source wrapper restores the complete opaque source kernel after the same full-state native preparation, without an injectivity or kernel-equality premise. -/
theorem native_private_from_aead {L : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (project : K → L) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) :
    RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH setup codec view failure allocation)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH setup codec erased)
      (nativeWriter writer) (sourcePending project key value) =
      RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.response (project value.kernel)) <$>
          nativePreparation (n := n) (source := source) setup codec allocation writer
            (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel) key value := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program
  change RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
    (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.response (project value.kernel)) <$>
      RegistrationNativePlatformSourceRecord.fromAeadWithHash
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH setup codec view failure allocation)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH setup codec erased)
        (nativeWriter writer)
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native
          (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel) key value) = _
  rw [native_from_aead setup codec view converted failure length allocation erased writer]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.nativePreparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.nativePreparation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_from_aead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_from_aead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sourcePending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sourcePending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_private_from_aead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_private_from_aead

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.nativePreparation includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.sourcePrepare,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.nativeSealing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_from_aead includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_from_aead,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.hidden_key,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.hidden_nonce]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_private_from_aead includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_from_aead]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_from_aead excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.fromAead_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceSealLower.sealing]
