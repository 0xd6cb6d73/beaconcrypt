-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentCreateProgram

/-! Actual fixed-pin creation internally supplies its nonhash query syntax. Exact full-state callback laws preserve CTX at those original coin, KEM-create and physical-owner branches while retaining every changing Word effect; later frontend commits use those reached facts internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

private def maskCreateWord (before : State n source P KemSK) : State n source P KemSK :=
  ((maskNative before.1.1, before.1.2), before.2)

private def maskCreateSource (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1, before.1.2), before.2)

private theorem mask_create_source (key : CtxKey) (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    projectState key cache (maskCreateWord before) = maskCreateSource (projectState key cache before) := rfl

private theorem finish_create_run (work : ServiceM n source P KemSK A) (before : State n source P KemSK) :
    (finishNative work).run before = (fun result => (result.1, maskCreateWord result.2)) <$> work.run before := rfl

private theorem finish_create_source_run
    (work : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH work).run before =
      (fun result => (result.1, maskCreateSource result.2)) <$> work.run before := rfl

private theorem effect_fixed_context_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (EnvEffects n).Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (same : ∀ record, afterEffect query ctx record = ctx) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((World.maskedQueries query).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((World.maskedNativeQueries query).run (projectState key ctx.2.cache before)) := by
  have law := effects_word_source decode ctxCrypto key crypto world stop direction ordinal query before ctx held
  simp only [same] at law
  have mapped := congrArg (fun work =>
    (fun result => ((result.1.1, maskCreateSource result.1.2), result.2)) <$> work) law
  simpa only [World.maskedQueries, World.queries, World.maskedNativeQueries, World.nativeQueries,
    finish_create_run, finish_create_source_run, simulateQ_map, StateT.run_map, Functor.map_map,
    mask_create_source] using mapped

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

private theorem allowed_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (edPin : Array U8 32#usize) (keyId : U64)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (allowed : QueryAllowed (n := n) (KemSK := KemSK) edPin keyId query)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((trusted setup checks representation created selected pairs publicKey challenge query).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH setup checks representation created
            selected pairs publicKey challenge query).run (projectState key ctx.2.cache before)) := by
  rcases allowed with ⟨coin, rfl⟩ | (rfl | rfl)
  · simpa only [trusted, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH,
      World.maskedNativeQueries, World.nativeQueries, RegistrationNativeBeaconFrontend.Trusted,
      OracleSpec.Range, OracleSpec.add_apply_inl] using
        effect_fixed_context_source decode ctxCrypto key crypto world stop direction ordinal (.inl coin) before ctx held
          (fun _ => rfl)
  · simpa only [trusted, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH,
      RegistrationNativeBeaconFrontend.Trusted, RegistrationNativeKemInterface.Spec,
      RegistrationNativeSecretWordKemInterface.Routed, RegistrationNativeSecretWordKemInterface.WordPoolSpec,
      PqxdhLiveKemBirth.PoolSpec, PqxdhLiveKemBirth.Range, OracleSpec.Range,
      OracleSpec.add_apply_inl, OracleSpec.add_apply_inr] using
        routed_kem_source setup selected pairs publicKey challenge false (.inr (.inl .create))
          decode ctxCrypto key crypto world stop direction ordinal before ctx
  · simpa only [trusted, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH,
      World.maskedNativeQueries, World.nativeQueries, RegistrationNativeBeaconFrontend.Trusted,
      OracleSpec.Range, OracleSpec.add_apply_inl] using
        effect_fixed_context_source decode ctxCrypto key crypto world stop direction ordinal
          (.inr (.appendOwner keyId edPin .fresh)) before ctx held (fun _ => rfl)

private theorem creation_bind_run {B : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ServiceM n source P KemSK A) (next : A → ServiceM n source P KemSK B)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((work >>= next).run before))).run ctx =
      (do let result ← (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal) (work.run before))).run ctx
          (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              ((next result.1.1).run result.1.2))).run result.2) := by
  simp only [simulateQ_bind, StateT.run_bind]

private theorem restricted_program_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (edPin : Array U8 32#usize) (keyId : U64)
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A)
    (certificate : AllQueriesSatisfy work (QueryAllowed (n := n) (KemSK := KemSK) edPin keyId))
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ (trusted setup checks representation created selected pairs publicKey challenge) work).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH setup checks representation created
            selected pairs publicKey challenge) work).run (projectState key ctx.2.cache before)) := by
  induction work using OracleComp.inductionOn generalizing before ctx with
  | pure value => rfl
  | query_bind query continuation ih =>
      obtain ⟨allowed, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp certificate
      simp only [simulateQ_bind, simulateQ_spec_query]
      rw [creation_bind_run, map_bind]
      let head := (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((trusted setup checks representation created selected pairs publicKey challenge query).run before))).run ctx
      let next : (((RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query ×
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
          (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) →
          ProbComp ((A × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
            (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) := fun actual =>
        (fun result => (result, actual.2)) <$>
          simulateQ (CellService.impl crypto world stop + CellService.coins)
            ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH setup checks representation created
              selected pairs publicKey challenge) (continuation actual.1.1)).run actual.1.2)
      have headSource := allowed_source setup checks representation created selected pairs publicKey challenge
        decode ctxCrypto key crypto world stop direction ordinal edPin keyId query allowed before ctx held
      calc
        _ = ((fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$> head) >>= next := by
          rw [bind_map_left]
          apply bind_congr_of_forall_mem_support
          intro result supported
          have post := trusted_prefix setup checks representation created selected pairs publicKey challenge
            decode ctxCrypto key crypto world stop direction ordinal query before ctx held result supported
          exact ih result.1.1 (tail result.1.1) result.1.2 result.2 post
        _ = _ := by
          rw [headSource]
          simp only [next, bind_map_left, StateT.run_bind, simulateQ_bind, map_bind]

/-- Actual fixed-pin creation restores its full owner result, entire original Word and unchanged complete CTX, deriving its precise syntax and every reached-prefix fact internally. -/
theorem program_joint_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ (trusted setup checks representation created selected pairs publicKey challenge)
            (program setup edPin mlPin keyId owners)).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH setup checks representation created
            selected pairs publicKey challenge) (program setup edPin mlPin keyId owners)).run
              (projectState key ctx.2.cache before)) :=
  restricted_program_source setup checks representation created selected pairs publicKey challenge
    decode ctxCrypto key crypto world stop direction ordinal edPin keyId (program setup edPin mlPin keyId owners)
      (program_queries setup edPin mlPin keyId owners) before ctx held

/-- Every actual supported owner-creation program retains the complete CTX state, deriving the fact internally from its exact joint source law while allowing all original Word/backend effects. -/
theorem program_context
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ (trusted setup checks representation created selected pairs publicKey challenge)
          (program setup edPin mlPin keyId owners)).run before))).run ctx)) :
    result.2 = ctx := by
  have projected : ((result.1.1, projectState key result.2.2.cache result.1.2), result.2) ∈ support
      ((fun actual => ((actual.1.1, projectState key actual.2.2.cache actual.1.2), actual.2)) <$>
        (simulateQ (Component.source decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            ((simulateQ (trusted setup checks representation created selected pairs publicKey challenge)
              (program setup edPin mlPin keyId owners)).run before))).run ctx) := by
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  rw [program_joint_source setup checks representation created selected pairs publicKey challenge
    decode ctxCrypto key crypto world stop direction ordinal edPin mlPin keyId owners before ctx held, support_map] at projected
  obtain ⟨native, _reached, matching⟩ := projected
  exact (congrArg Prod.snd matching).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_joint_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_joint_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_context

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_joint_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_joint_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routed_kem_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_joint_source includes [
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_context includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_joint_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_context includes [
  support_map]
