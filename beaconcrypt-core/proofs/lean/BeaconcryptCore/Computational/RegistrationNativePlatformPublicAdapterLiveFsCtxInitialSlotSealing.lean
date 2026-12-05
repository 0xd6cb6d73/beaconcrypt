-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport
/-! Typed first-record CTX sealing uses an opaque selected material slot or a genuinely known material. Known-material commitment queries use the same shared ROM; selected sealing retains the original explicit nonce-refusal result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending (Pending)
open RawCtxSelectedMessageKey (Slot)
variable {K : Type}

/-- Native key bytes are read only from an explicitly known material. -/
def knownKey (material : ratchet.RatchetMaterial) : CtxKey :=
  ⟨PqxdhRefinement.absBytes material.key.bytes, by simpa only [PqxdhRefinement.absBytes, List.length_map, UScalar.ofNatCore_val_eq] using material.key.bytes.property⟩

def knownNonce (material : ratchet.RatchetMaterial) : CtxNonce :=
  ⟨PqxdhRefinement.absBytes material.nonce.bytes, by simpa only [PqxdhRefinement.absBytes, List.length_map, UScalar.ofNatCore_val_eq] using material.nonce.bytes.property⟩

noncomputable def hashLift : QueryImpl CtxRO (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) :=
  fun query => simulateQ RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.embed
    (simulateQ AdaptiveCtxSharedTarget.forward (RawCtxSelectedMessageSealing.hashLift query))

/-- The AD, sequence and sender are literal public source fields. -/
def context (value : Pending K) : CtxRecordContext :=
  ⟨⟨PqxdhRefinement.absBytes value.context.associated_data, value.sequence.val, value.context.sender_kid.val⟩,
    by simpa only [PqxdhRefinement.absBytes, List.length_map, UScalar.ofNatCore_val_eq] using value.context.associated_data.property, value.sequence.bv.isLt, value.context.sender_kid.bv.isLt⟩

/-- The selected key is absent from the executable argument list; known material stays local and shares the same ROM. -/
noncomputable def call (crypto : Pqxdh.Crypto) (value : Pending K) (plaintext : Slice U8) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec (Option CtxRomRecord) :=
  match value.material with
  | .hidden nonce => RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall
      ⟨nonce, context value, TranscriptAuthParts.absSlice plaintext⟩
  | .known material => some <$> simulateQ hashLift
      (ctxSeal crypto (knownKey material) ⟨knownNonce material, context value, TranscriptAuthParts.absSlice plaintext⟩)

/-- Every known-material hash computation reaches the same actual shared ROM/cache in either component mode. -/
theorem hash_source {A : Type} (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp CtxRO A) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (result.1, result.2.cache)) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key) (simulateQ hashLift work)).run before =
      (simulateQ ctxRandomOracle work).run before.cache := by
  change (fun result => (result.1, result.2.cache)) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.embed ∘ₛ
          (AdaptiveCtxSharedTarget.forward ∘ₛ RawCtxSelectedMessageSealing.hashLift)) work)).run before = _
  rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.program_source,
    AdaptiveCtxSharedModes.forward_complete]
  have shared := AdaptiveCtxSharedTarget.cache_schedule (simulateQ RawCtxSelectedMessageSealing.hashLift work)
    (before.cache, before.selected.1.publicInputs)
  have literal := RawCtxSelectedMessageSealing.hash_interpretation work before.cache
  simpa only [Functor.map_map, Prod.map_def, id_eq,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.install,
    AdaptiveCtxSharedModes.replaceShared, Function.comp_def] using shared.trans literal

/-- Known material keeps the literal typed source seal and same authoritative cache, even when its bytes alias the selected key. -/
theorem known_source (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (value : Pending K) (material : ratchet.RatchetMaterial) (plaintext : Slice U8)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (result.1, result.2.cache)) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key)
        (call crypto {value with material := .known material} plaintext)).run before =
      (fun result => (some result.1, result.2)) <$>
        (simulateQ ctxRandomOracle (ctxSeal crypto (knownKey material)
          ⟨knownNonce material, context value, TranscriptAuthParts.absSlice plaintext⟩)).run before.cache := by
  have mapped := congrArg (Functor.map (fun result => (some result.1, result.2)))
    (hash_source real decode crypto key
      (ctxSeal crypto (knownKey material) ⟨knownNonce material, context value, TranscriptAuthParts.absSlice plaintext⟩) before)
  simpa only [call, context, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using mapped

/-- A first selected nonce uses the original typed CTX source and retains its entire component state. -/
theorem hidden_fresh (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (value : Pending K) (nonce : CtxNonce) (plaintext : Slice U8)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) (fresh : nonce ∉ before.selected.1.usedNonces) :
    (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key)
      (call crypto {value with material := .hidden nonce} plaintext)).run before = (do
        let sealed ← (simulateQ ctxRandomOracle (ctxSeal crypto key
          ⟨nonce, context value, TranscriptAuthParts.absSlice plaintext⟩)).run before.cache
        pure (some sealed.1, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before
          ⟨nonce, context value, TranscriptAuthParts.absSlice plaintext⟩ sealed.1 sealed.2)) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh decode crypto key _ before fresh

/-- Reused selected nonces retain the exact explicit analysis refusal and unchanged component poststate. -/
theorem hidden_repeat (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (value : Pending K) (nonce : CtxNonce) (plaintext : Slice U8)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) (used : nonce ∈ before.selected.1.usedNonces) :
    (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key)
      (call crypto {value with material := .hidden nonce} plaintext)).run before = pure (none, before) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_repeat decode crypto key _ before used

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownKey

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.hashLift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.hashLift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.call

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.hash_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.known_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.hidden_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.hidden_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.hidden_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.hidden_repeat

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.call excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.keyAt, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.call includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.hashLift]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.hash_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.program_source, BeaconcryptCore.Computational.AdaptiveCtxSharedModes.forward_complete, BeaconcryptCore.Computational.AdaptiveCtxSharedTarget.cache_schedule]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.known_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.hash_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.hidden_fresh includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.hidden_repeat includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_repeat]
