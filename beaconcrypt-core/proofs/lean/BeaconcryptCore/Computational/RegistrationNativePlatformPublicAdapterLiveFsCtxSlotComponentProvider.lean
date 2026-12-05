-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentNativeMask
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotProvider

/-! The original private KEM provider forwards its actual coins and complete reached pool/phase through the component cell embedding. Current Native, every permanent receipt, root cache and all CTX histories remain unchanged by that embedding. Source restoration and supported-prefix facts are derived from the actual callbacks without a caller source, freshness or provider-poststate certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

/-- Existing actual cell and coin work embeds literally into the common service channel, without a source evaluator. -/
noncomputable def cellWork
    (work : StateT (State n source P KemSK) (OracleComp (BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Spec + unifSpec)) A) :
    ServiceM n source P KemSK A := fun before => simulateQ cellQueries (work.run before)

/-- The original private provider operation retains its entire actual reached provider state on every reply. -/
noncomputable def provider
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A) :
    ServiceM n source P KemSK A := cellWork (providerWork work)

/-- Exact provider interpretation keeps the original coin computation and all reached Word/CTX coordinates. -/
theorem provider_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((provider work).run before))).run ctx =
      (fun result => ((result.1, ((before.1.1, (result.2, before.1.2.2)), before.2)), ctx)) <$>
        work.run before.1.2.1 := by
  change (simulateQ (Component.source decode ctxCrypto key)
    (simulateQ (evaluateCells crypto world stop direction ordinal)
      (simulateQ cellQueries ((providerWork work).run before)))).run ctx = _
  rw [Component.source_cells]
  simp only [providerWork, StateT.run, simulateQ_map, coins_source, Functor.map_map]

/-- The actual provider restores its complete original Word and unchanged entire CTX state without a source or invariant premise. -/
theorem provider_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((provider work).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.providerWorkH work).run
            (projectState key ctx.2.cache before)) := by
  rw [provider_run]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.providerWorkH, StateT.run,
    simulateQ_map, original_coins_source, Functor.map_map]
  rfl

/-- Every actual provider operation preserves all complete prefix facts while retaining its actual pool/phase result. -/
theorem provider_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((provider work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [provider_run, support_map] at supported
  obtain ⟨raw, _reached, rfl⟩ := supported
  exact held


section Routed
variable {I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)

/-- The original Early exposed/ordinary routing is embedded literally, without a new provider or key sample. -/
noncomputable def routedKem (exposed : Bool) :
    QueryImpl (RegistrationNativeSecretWordKemInterface.Routed KemSK) (ServiceM n source P KemSK) :=
  fun query => cellWork (BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kemProvider
    setup selected pairs publicKey challenge exposed query)

/-- An entered optional KEM read uses the same literal original provider reveal query. -/
noncomputable def readKem (handle : Nat) : ServiceM n source P KemSK (Option KemSK) :=
  routedKem setup selected pairs publicKey challenge false (.inr (.inl (.reveal handle)))

/-- Every actual routed provider query preserves its original reply, complete reached Word and entire unchanged CTX state. -/
theorem routed_kem_source (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((routedKem setup selected pairs publicKey challenge exposed query).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kemProviderH setup selected pairs publicKey challenge
            exposed query).run (projectState key ctx.2.cache before)) := by
  rcases query with query | (query | keyQuery)
  · exact provider_source decode ctxCrypto key crypto world stop direction ordinal _ before ctx
  · exact provider_source decode ctxCrypto key crypto world stop direction ordinal _ before ctx
  · cases exposed <;> exact provider_source decode ctxCrypto key crypto world stop direction ordinal _ before ctx

/-- All routed provider branches derive full supported prefix preservation internally, including optional absent replies. -/
theorem routed_kem_prefix (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((routedKem setup selected pairs publicKey challenge exposed query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rcases query with query | (query | keyQuery)
  · exact provider_prefix decode ctxCrypto key crypto world stop direction ordinal _ before ctx held result supported
  · exact provider_prefix decode ctxCrypto key crypto world stop direction ordinal _ before ctx held result supported
  · cases exposed <;> exact provider_prefix decode ctxCrypto key crypto world stop direction ordinal _ before ctx held result supported

/-- The actual entered KEM read retains its optional reply, full provider transcript/poststate and all original Word/CTX coordinates. -/
theorem read_kem_source (handle : Nat)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((readKem setup selected pairs publicKey challenge handle).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kemQueryH setup selected pairs publicKey challenge handle).run
            (projectState key ctx.2.cache before)) :=
  routed_kem_source setup selected pairs publicKey challenge false (.inr (.inl (.reveal handle)))
    decode ctxCrypto key crypto world stop direction ordinal before ctx

/-- An actual entered optional KEM read preserves the complete combined prefix without a reply-success or poststate condition. -/
theorem read_kem_prefix (handle : Nat)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Option KemSK × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((readKem setup selected pairs publicKey challenge handle).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 :=
  routed_kem_prefix setup selected pairs publicKey challenge false (.inr (.inl (.reveal handle)))
    decode ctxCrypto key crypto world stop direction ordinal before ctx held result supported

end Routed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.cellWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.cellWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routedKem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routedKem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.readKem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.readKem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routed_kem_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routed_kem_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routed_kem_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routed_kem_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_kem_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_kem_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_kem_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_kem_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_cells,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.coins_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.original_coins_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routed_kem_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_kem_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routed_kem_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_kem_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routed_kem_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.cellWork excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
