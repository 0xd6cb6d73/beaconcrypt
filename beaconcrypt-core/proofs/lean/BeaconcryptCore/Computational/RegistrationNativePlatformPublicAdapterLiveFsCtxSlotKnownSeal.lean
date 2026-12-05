-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotKnown
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal

/-! Literal known-key sealing uses the internally allocated history entry. The private source adapter retains the original selected history, every unrelated known history and the authoritative cache, including aliases of the selected key. A fresh entry is derived from the initialized compiler rather than supplied as an endpoint nonce condition. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known
open CtxRomAuth AdaptiveCtxReceive

/-- A known-key seal is literally one known request; the compiler allocates its history index. -/
def sealCall (key : CtxKey) (decode : RawDecoder) (input : CtxSealInput) :
    OracleComp Spec (Option CtxRomRecord) :=
  Spec.query (.inr ⟨key, decode, .inl (.inr (.inr input))⟩)

/-- Source-only selection of the actual known entry for the existing local source equations. -/
def entryState (before : AdaptiveCtxDynamicKnownKeys.SourceState) (index : Nat) :
    AdaptiveCtxDynamicKnownKeys.SourceState := { before with selected := before.others index }

/-- Source-only restoration updates exactly the allocated known entry and the shared cache. -/
def retain (before : AdaptiveCtxDynamicKnownKeys.SourceState) (index : Nat)
    (after : AdaptiveCtxDynamicKnownKeys.SourceState) : AdaptiveCtxDynamicKnownKeys.SourceState :=
  { before with others := Function.update before.others index after.selected, cache := after.cache }

/-- Every literal known query is the same actual local real-key operation with its complete source poststate. -/
theorem known_as_selected (real : Bool) (targetDecode : RawDecoder) (crypto : Pqxdh.Crypto) (targetKey : CtxKey)
    (index : Nat) (key : CtxKey) (decode : RawDecoder) (query : ReceiveSpec.Domain)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (AdaptiveCtxDynamicKnownKeys.sourceImpl real targetDecode crypto targetKey
      (.inr ⟨index, key, decode, query⟩)).run before =
    Prod.map id (retain before index) <$>
      (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key (.inl query)).run (entryState before index) := by
  change (do
    let result ← (simulateQ AdaptiveCtxSharedHash.hashImpl
      ((AdaptiveCtxSharedModes.localImpl true decode crypto key query).run (before.others index))).run before.cache
    pure (result.1.1, {before with others := Function.update before.others index result.1.2, cache := result.2})) =
    Prod.map id (retain before index) <$>
      (do
        let result ← (simulateQ AdaptiveCtxSharedHash.hashImpl
          ((AdaptiveCtxSharedModes.localImpl true decode crypto key query).run (before.others index))).run before.cache
        pure (result.1.1, {entryState before index with selected := result.1.2, cache := result.2}))
  simp only [map_bind, map_pure, Prod.map_def, id_eq, retain]

/-- The exact known-seal source state uses the existing complete real-seal update at this allocated entry. -/
def afterSeal (before : AdaptiveCtxDynamicKnownKeys.SourceState) (index : Nat)
    (input : CtxSealInput) (record : CtxRomRecord) (cache : CtxRO.QueryCache) :
    AdaptiveCtxDynamicKnownKeys.SourceState :=
  retain before index (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after
    (entryState before index) input record cache)

/-- The locally preserved untouched-entry invariant gives actual known sealing with no nonce refusal or key-inequality condition. -/
theorem seal_source (real : Bool) (targetDecode : RawDecoder) (crypto : Pqxdh.Crypto) (targetKey : CtxKey)
    (key : CtxKey) (decode : RawDecoder) (input : CtxSealInput) (next : Nat)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) (untouched : Untouched (next, before)) :
    (simulateQ (source real targetDecode crypto targetKey) (sealCall key decode input)).run (next, before) =
      (do
        let result ← (simulateQ ctxRandomOracle (ctxSeal crypto key input)).run before.cache
        pure (some result.1, (next + 1, afterSeal before next input result.1 result.2))) := by
  have pristine : before.others next = AdaptiveCtxSharedModes.initialEntry := untouched next (Nat.le_refl next)
  have fresh : input.nonce ∉ (entryState before next).selected.1.usedNonces := by
    simpa only [entryState, pristine, AdaptiveCtxSharedModes.initialEntry,
      AdaptiveCtxSharedFamily.initialLocal, AdaptiveCtxSharedHash.separate,
      AdaptiveCtxCanonical.canonicalInitial, emptyCtxHandlerState] using
      (show input.nonce ∉ ([] : List CtxNonce) from List.not_mem_nil)
  have selected := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh
    decode crypto key input (entryState before next) fresh
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall,
    simulateQ_spec_query] at selected
  rw [sealCall, simulateQ_spec_query, known_run, known_as_selected]
  rw [selected]
  simp only [map_bind, map_pure, Prod.map_def, id_eq, afterSeal, entryState]

/-- Every actual adaptive prefix derives its next known seal internally, including repeated key and nonce bytes. -/
theorem program_seal_source (real : Bool) (targetDecode : RawDecoder) (crypto : Pqxdh.Crypto)
    (targetKey : CtxKey) {A : Type} (work : OracleComp Spec A)
    (key : A → CtxKey) (decode : A → RawDecoder) (input : A → CtxSealInput) :
    (simulateQ (source real targetDecode crypto targetKey)
      (work >>= fun value => sealCall (key value) (decode value) (input value))).run
        (0, AdaptiveCtxDynamicKnownKeys.initialSource) =
      (do
        let reached ← (simulateQ (source real targetDecode crypto targetKey) work).run
          (0, AdaptiveCtxDynamicKnownKeys.initialSource)
        let sealed ← (simulateQ ctxRandomOracle (ctxSeal crypto (key reached.1) (input reached.1))).run reached.2.2.cache
        pure (some sealed.1, (reached.2.1 + 1,
          afterSeal reached.2.2 reached.2.1 (input reached.1) sealed.1 sealed.2))) := by
  rw [simulateQ_bind]
  change ((simulateQ (source real targetDecode crypto targetKey) work).run
    (0, AdaptiveCtxDynamicKnownKeys.initialSource) >>= fun reached => _) = _
  apply bind_congr_of_forall_mem_support
  intro reached supported
  exact seal_source real targetDecode crypto targetKey (key reached.1) (decode reached.1)
    (input reached.1) reached.2.1 reached.2.2
    (program_untouched real targetDecode crypto targetKey work reached supported)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.sealCall' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.sealCall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.entryState' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.entryState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.retain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.known_as_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.known_as_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.afterSeal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.afterSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.seal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.seal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.program_seal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.program_seal_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.program_seal_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.program_untouched,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.seal_source,
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.sealCall excludes [
  BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.Untouched,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.entryState]
