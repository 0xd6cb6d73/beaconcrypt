-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinarySourceJournal
/-! An ordinary selected-material sealing suffix executes the actual stateful frame writer after the selected CTX reply. The executable client receives the nonce, public context, plaintext and frame address, with no selected-key argument or cache access. Its local source correspondence retains the exact writer P and shared cache; global handle selection, nonce/alias stops and source-program transport are separate consuming obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
variable {P E : Type}

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl


private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl


def key (input : RawCtxSourceSend.SealInput) : CtxKey :=
  ⟨absBytes input.material.key.bytes, by simp [absBytes]⟩

def nonce (input : RawCtxSourceSend.SealInput) : CtxNonce :=
  ⟨absBytes input.material.nonce.bytes, by simp [absBytes]⟩

def context (input : RawCtxSourceSend.SealInput) (admitted : input.context.associatedData.length = 151) : CtxRecordContext :=
  ⟨⟨input.context.associatedData, input.sequence.val, input.context.senderId.val⟩,
    admitted, input.sequence.bv.isLt, input.context.senderId.bv.isLt⟩

def sealInput (input : RawCtxSourceSend.SealInput) (admitted : input.context.associatedData.length = 151) : CtxSealInput :=
  ⟨nonce input, context input admitted, input.context.plaintext⟩

def frame (sequence sender : U64) (record : CtxRomRecord) : RawCtxReceive.DecodedFrame :=
  ⟨sequence, sender, record.encode⟩

noncomputable def source (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxSourceSeal.SealSpec (StateT (P × CtxRO.QueryCache) ProbComp)
  | .inl input => fun before => pure (some (crypto.aeadSeal input.key input.nonce input.associatedData input.plaintext), before)
  | .inr (.inl bytes) => fun before => (fun result => (some result.1.toList, before.1, result.2)) <$>
      (ctxRandomOracle ((), bytes)).run before.2
  | .inr (.inr selected) => fun before => (fun result => (result.1, result.2, before.2)) <$>
      (RegistrationNativePlatformOrdinaryWriter.write reserve selected).run before.1

/-- The actual ordinary detached AEAD, shared commitment and current fallible writer form one typed CTX seal followed by that same writer, at every source sequence and sender. -/
theorem source_seal (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxSourceSend.SealInput) (admitted : input.context.associatedData.length = 151)
    (before : P × CtxRO.QueryCache) :
    (simulateQ (source crypto reserve) (RawCtxSourceSeal.sealInput input)).run before = (do
      let sealed ← (simulateQ ctxRandomOracle (ctxSeal crypto (key input) (sealInput input admitted))).run before.2
      let written ← (RegistrationNativePlatformOrdinaryWriter.write reserve (frame input.sequence input.context.senderId sealed.1)).run before.1
      pure (written.1, written.2, sealed.2)) := by
  simp only [RawCtxSourceSeal.sealInput, simulateQ_bind, simulateQ_spec_query,
    source, StateT.run, bind_apply, pure_bind, admitted, ite_true, crypto.aeadSeal_tag_length]
  simp only [ctxSeal, key, sealInput, nonce, context, simulateQ_bind, simulateQ_spec_query,
    simulateQ_pure, bind_apply, pure_apply, pure_bind, bind_map_left, bind_assoc,
    source, RawCtxSourceSeal.aeadInput, RawCtxSourceSeal.hashInput, RawCtxSourceSeal.frame, outerInput,
    BeaconcryptCore.Refinement.RepresentationBridge.absMaterial]
  simp only [frame, CtxRomRecord.encode, CtxRomRecord.toRecordCipher, Pqxdh.RecordCipher.encode, bind_pure_comp]
  rfl

/-- The actual writer runs after the selected reply and receives no selected material or selected-key argument. The outer option represents a component nonce stop. -/
noncomputable def client (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sequence sender : U64) (input : CtxSealInput) :
    StateT P (OracleComp Spec) (Option (Option Pqxdh.Bytes)) := fun previous => do
  let sealed ← RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall input
  match sealed with
  | none => pure (none, previous)
  | some record =>
      simulateQ PqxdhServerAuthCtxAmbient.coin
        ((fun written => (some written.1, written.2)) <$>
          (RegistrationNativePlatformOrdinaryWriter.write reserve (frame sequence sender record)).run previous)

/-- For any fixed key-free decoder a fresh selected nonce runs the exact dynamic frame writer after the component's actual seal. -/
theorem client_fresh (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sequence sender : U64) (input : CtxSealInput) (previous : P) (before : SourceState)
    (fresh : input.nonce ∉ before.selected.1.usedNonces) :
    (simulateQ (sourceImpl true decode crypto key) ((client reserve sequence sender input).run previous)).run before = (do
      let sealed ← (simulateQ ctxRandomOracle (ctxSeal crypto key input)).run before.cache
      let written ← (RegistrationNativePlatformOrdinaryWriter.write reserve (frame sequence sender sealed.1)).run previous
      pure ((some written.1, written.2), RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before input sealed.1 sealed.2)) := by
  simp only [client, StateT.run, simulateQ_bind, bind_apply]
  have selected := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh decode crypto key input before fresh
  dsimp only [StateT.run] at selected
  rw [selected]
  simp only [bind_assoc, pure_bind]
  apply bind_congr
  intro sealed
  have coins := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.source_coins
    (A := Option (Option Pqxdh.Bytes) × P) crypto key decode
  dsimp only [StateT.run] at coins
  rw [coins]
  simp only [bind_pure_comp, Functor.map_map]

/-- Reusing the selected nonce stops before every source writer and preserves all actual physical/component state. -/
theorem client_repeat (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sequence sender : U64) (input : CtxSealInput) (previous : P) (before : SourceState)
    (used : input.nonce ∈ before.selected.1.usedNonces) :
    (simulateQ (sourceImpl true decode crypto key) ((client reserve sequence sender input).run previous)).run before =
      pure ((none, previous), before) := by
  simp only [client, StateT.run, simulateQ_bind, bind_apply]
  have selected := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_repeat decode crypto key input before used
  dsimp only [StateT.run] at selected
  rw [selected]
  simp only [pure_bind, simulateQ_pure]
  rfl

/-- The selected-key-free executable client implements the actual ordinary source seal at every sequence and sender with the literal dynamic writer and common hash cache. -/
theorem client_source (crypto : Pqxdh.Crypto) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxSourceSend.SealInput) (admitted : input.context.associatedData.length = 151)
    (previous : P) (before : SourceState) (fresh : nonce input ∉ before.selected.1.usedNonces) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto (key input))
        ((client reserve input.sequence input.context.senderId (sealInput input admitted)).run previous)).run before =
      (fun result => (some result.1, result.2)) <$>
        (simulateQ (source crypto reserve) (RawCtxSourceSeal.sealInput input)).run (previous, before.cache) := by
  rw [client_fresh crypto (key input) decode reserve input.sequence input.context.senderId (sealInput input admitted) previous before fresh,
    source_seal crypto reserve input admitted (previous, before.cache)]
  simp only [map_bind, map_pure]
  apply bind_congr
  intro sealed
  rfl

/-- The selected suffix's source interpreter is exactly the existing current dynamic native sealer with the same hash cache and allocator state. -/
theorem source_native (setup : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    source setup.crypto reserve = RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.source setup reserve ∘ₛ
      RegistrationNativePlatformOrdinaryWorldSeal.inject := by
  funext selected before
  rcases selected with input | (bytes | selected)
  all_goals simp only [QueryImpl.apply_compose, RegistrationNativePlatformOrdinaryWorldSeal.inject,
    simulateQ_spec_query, source, RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.source]
  · rw [RawCtxMixedShared.shared_sealing, map_pure]
  · rw [RawCtxMixedShared.shared_hash]
    simp only [bind_pure_comp, Functor.map_map]

/-- The literal current native source sealing program, including actual mutable platform and counter effects, projects to precisely this dynamic shared-cache sealer. -/
theorem actual_source {I KemSK Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxSourceSend.SealInput) (counts : PqxdhRecordLiftWorld.Counts)
    (previous : P) (cache : CtxRO.QueryCache) :
    (fun result => (result.1.1, result.2, result.1.2.2)) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (simulateQ RegistrationNativePlatformOrdinaryWorldSeal.inject (RawCtxSourceSeal.sealInput input))).run (counts, cache)).run previous =
      (simulateQ (source setup.source.crypto reserve) (RawCtxSourceSeal.sealInput input)).run (previous, cache) := by
  rw [source_native setup.source reserve, QueryImpl.simulateQ_compose]
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_program setup codec reserve
    (simulateQ RegistrationNativePlatformOrdinaryWorldSeal.inject (RawCtxSourceSeal.sealInput input)) (previous, (counts, cache))
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinary_flatten] at actual
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.ordinaryProject, Functor.map_map, Prod.map, id_eq] using actual

/-- The key-free selected client executes the literal current native sealing suffix at any reached sequence, preserving its exact optional reply, actual writer P and common commitment cache. -/
theorem actual_client {I KemSK Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxSourceSend.SealInput) (admitted : input.context.associatedData.length = 151)
    (counts : PqxdhRecordLiftWorld.Counts) (previous : P) (before : SourceState)
    (fresh : nonce input ∉ before.selected.1.usedNonces) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode setup.source.crypto (key input))
        ((client reserve input.sequence input.context.senderId (sealInput input admitted)).run previous)).run before =
      (fun result => (some result.1.1, result.2, result.1.2.2)) <$>
        ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
          (simulateQ RegistrationNativePlatformOrdinaryWorldSeal.inject (RawCtxSourceSeal.sealInput input))).run
            (counts, before.cache)).run previous := by
  have actual := congrArg (fun computation => (fun result => (some result.1, result.2)) <$> computation)
    (actual_source setup codec reserve input counts previous before.cache)
  simp only [Functor.map_map] at actual
  exact (client_source setup.source.crypto decode reserve input admitted previous before fresh).trans actual.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source_seal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.client_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.client_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.client_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.client_repeat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.client_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.actual_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.actual_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.actual_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.actual_client
