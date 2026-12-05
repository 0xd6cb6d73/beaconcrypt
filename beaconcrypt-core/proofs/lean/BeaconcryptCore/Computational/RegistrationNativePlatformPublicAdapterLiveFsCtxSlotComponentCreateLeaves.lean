-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentServerAccept

/-! Literal trusted Create and Bundle callbacks retain their original charged World effects, classical backend, stateful provider and pure excluded-query fallbacks. Concrete source and supported-prefix laws preserve every reached state without a caller whole-method scope or source certificate. -/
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
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

private def zeroSecret : MlKemSharedSecret := List.Vector.replicate 32 0
private def zeroCiphertext : MlKem768Ciphertext := List.Vector.replicate 1088 0

/-- Actual trusted constructor callbacks keep the original World/current-mask, classical and routed provider branches, with literal original pure fallbacks on the excluded secret-valued queries. -/
noncomputable def trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) (ServiceM n source P KemSK)
  | .inl query => World.maskedQueries query
  | .inr (.inl query) => ServerAccept.primitive setup checks representation created.seed query
  | .inr (.inr (.inl .create)) => routedKem setup selected pairs publicKey challenge false (.inr (.inl .create))
  | .inr (.inr (.inl (.reveal handle))) => readKem setup selected pairs publicKey challenge handle
  | .inr (.inr (.inl (.decapsulate _ _))) => pure none
  | .inr (.inr (.inr _)) => pure (zeroCiphertext, zeroSecret)

/-- Every actual trusted constructor query restores its complete original native Word marginal using concrete callbacks internally, without a caller syntax, source or poststate certificate. -/
theorem trusted_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((trusted setup checks representation created selected pairs publicKey challenge query).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH setup checks representation created
          selected pairs publicKey challenge query).run (projectState key ctx.2.cache before)) := by
  rcases query with query | (query | (query | query))
  · have law := World.masked_query_source decode ctxCrypto key crypto world stop direction ordinal query before ctx held
    rw [interpret_query_run, native_interpret_query_run] at law
    simpa only [Functor.map_map, Prod.map_def, id_eq, trusted, World.maskedNativeQueries, World.nativeQueries,
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH,
      RegistrationNativeBeaconFrontend.Trusted, OracleSpec.Range, OracleSpec.add_apply_inl] using law
  · have law := ServerAccept.primitive_source setup checks representation created.seed
      decode ctxCrypto key crypto world stop direction ordinal query before ctx
    simpa only [Functor.map_map, id_map', trusted,
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH,
      RegistrationNativeBeaconFrontend.Trusted, RegistrationNativeKemInterface.Spec,
      OracleSpec.Range, OracleSpec.add_apply_inl, OracleSpec.add_apply_inr] using
        congrArg (fun work => Prod.fst <$> work) law
  · cases query with
    | create =>
        have law := routed_kem_source setup selected pairs publicKey challenge false (.inr (.inl .create))
          decode ctxCrypto key crypto world stop direction ordinal before ctx
        simpa only [Functor.map_map, id_map', trusted,
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH,
          RegistrationNativeBeaconFrontend.Trusted, RegistrationNativeKemInterface.Spec,
          RegistrationNativeSecretWordKemInterface.Routed, RegistrationNativeSecretWordKemInterface.WordPoolSpec,
          PqxdhLiveKemBirth.PoolSpec, PqxdhLiveKemBirth.Range, OracleSpec.Range, OracleSpec.add_apply_inl, OracleSpec.add_apply_inr] using
            congrArg (fun work => Prod.fst <$> work) law
    | reveal handle =>
        have law := read_kem_source setup selected pairs publicKey challenge handle
          decode ctxCrypto key crypto world stop direction ordinal before ctx
        simpa only [Functor.map_map, id_map', trusted,
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH,
          RegistrationNativeBeaconFrontend.Trusted, RegistrationNativeKemInterface.Spec,
          PqxdhLiveKemBirth.PoolSpec, PqxdhLiveKemBirth.Range, OracleSpec.Range, OracleSpec.add_apply_inl, OracleSpec.add_apply_inr] using
            congrArg (fun work => Prod.fst <$> work) law
    | decapsulate handle ciphertext =>
        simp only [trusted, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH,
          RegistrationNativeBeaconFrontend.Trusted, RegistrationNativeKemInterface.Spec,
          PqxdhLiveKemBirth.PoolSpec, PqxdhLiveKemBirth.Range, OracleSpec.add_apply_inl, OracleSpec.add_apply_inr]
        simp only [StateT.run_pure, simulateQ_pure, map_pure]
  · simp only [trusted, StateT.run_pure, simulateQ_pure, map_pure,
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH]
    rfl

/-- Each actual trusted constructor query supplies its full reached combined prefix from the same supported result, including provider absence and every World refusal. -/
theorem trusted_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((trusted setup checks representation created selected pairs publicKey challenge query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rcases query with query | (query | (query | query))
  · apply World.masked_query_prefix decode ctxCrypto key crypto world stop direction ordinal query before ctx held
      (result.1.1, (result.1.2, result.2))
    rw [interpret_query_run, support_map]
    exact ⟨result, supported, rfl⟩
  · exact ServerAccept.primitive_prefix setup checks representation created.seed
      decode ctxCrypto key crypto world stop direction ordinal query before ctx held result supported
  · cases query with
    | create =>
        exact routed_kem_prefix setup selected pairs publicKey challenge false (.inr (.inl .create))
          decode ctxCrypto key crypto world stop direction ordinal before ctx held result supported
    | reveal handle =>
        exact read_kem_prefix setup selected pairs publicKey challenge handle
          decode ctxCrypto key crypto world stop direction ordinal before ctx held result supported
    | decapsulate handle ciphertext =>
        dsimp only [RegistrationNativeBeaconFrontend.Trusted, RegistrationNativeKemInterface.Spec,
          PqxdhLiveKemBirth.PoolSpec, PqxdhLiveKemBirth.Range, OracleSpec.Range,
          OracleSpec.add_apply_inl, OracleSpec.add_apply_inr] at result supported
        change result ∈ support (pure ((none, before), ctx)) at supported
        rw [support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact held
  · change result ∈ support (pure (((zeroCiphertext, zeroSecret), before), ctx)) at supported
    rw [support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held

private theorem trusted_interpreted_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    Prod.map id (fun state : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) =>
      projectState key state.2.2.cache state.1) <$>
      (interpret decode ctxCrypto key crypto world stop direction ordinal
        (trusted setup checks representation created selected pairs publicKey challenge) query).run (before, ctx) =
      (nativeInterpret crypto world stop
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH setup checks representation created
          selected pairs publicKey challenge) query).run (projectState key ctx.2.cache before) := by
  rw [interpret_query_run, native_interpret_query_run]
  simpa only [Functor.map_map, Prod.map_def, id_eq] using
    trusted_source setup checks representation created selected pairs publicKey challenge
      decode ctxCrypto key crypto world stop direction ordinal query before ctx held

private theorem trusted_interpreted_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query ×
      (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((interpret decode ctxCrypto key crypto world stop direction ordinal
      (trusted setup checks representation created selected pairs publicKey challenge) query).run (before, ctx))) :
    PrefixInv key result.2.2 result.2.1 := by
  rw [interpret_query_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact trusted_prefix setup checks representation created selected pairs publicKey challenge
    decode ctxCrypto key crypto world stop direction ordinal query before ctx held raw reached

/-- Every adaptive program over the literal original trusted constructor callback restores its complete native Word marginal. Pure excluded-query fallbacks remain literal implementation data, not a general cryptographic Trusted semantics. -/
theorem trusted_program_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ (trusted setup checks representation created selected pairs publicKey challenge) work).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH setup checks representation created
          selected pairs publicKey challenge) work).run (projectState key ctx.2.cache before)) := by
  rw [interpret_program_run, ← native_interpret_program_run]
  simpa only [Functor.map_map, Prod.map_def, id_eq] using
    (OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
      (interpret decode ctxCrypto key crypto world stop direction ordinal
        (trusted setup checks representation created selected pairs publicKey challenge))
      (nativeInterpret crypto world stop
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH setup checks representation created
          selected pairs publicKey challenge))
      (fun state => PrefixInv key state.2 state.1)
      (fun state => projectState key state.2.2.cache state.1)
      (fun query state held => trusted_interpreted_prefix setup checks representation created selected pairs publicKey challenge
        decode ctxCrypto key crypto world stop direction ordinal query state.1 state.2 held)
      (fun query state held => trusted_interpreted_source setup checks representation created selected pairs publicKey challenge
        decode ctxCrypto key crypto world stop direction ordinal query state.1 state.2 held)
      work (before, ctx) held)

/-- Every supported adaptive program over the actual trusted constructor callbacks derives its full reached combined prefix internally from those same concrete query results. -/
theorem trusted_program_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ (trusted setup checks representation created selected pairs publicKey challenge) work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [interpret_program_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (interpret decode ctxCrypto key crypto world stop direction ordinal
      (trusted setup checks representation created selected pairs publicKey challenge))
    (fun state => PrefixInv key state.2 state.1)
    (fun query state held => trusted_interpreted_prefix setup checks representation created selected pairs publicKey challenge
      decode ctxCrypto key crypto world stop direction ordinal query state.1 state.2 held)
    work (before, ctx) held raw reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_program_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routedKem,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.readKem]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routed_kem_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_kem_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routed_kem_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_kem_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_program_source includes [
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv']

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_prefix,
  OracleComp.simulateQ_run_preserves_inv_of_query]
