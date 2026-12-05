-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentCreateLeaves
import BeaconcryptCore.Computational.RegistrationNativeBeaconCreateLift

/-! Fixed-pin Create has an owner-only query program with the same two original samples, private KEM creation and physical owner allocation. Its source-neutral native run keeps the supplied local native environment unchanged; symbolic environment and whole-Word commits are separate interfaces. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK I A : Type} {base : OracleSpec I}

private def createCoins : QueryImpl unifSpec (OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK)) :=
  fun query => (RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl (.inl query))

/-- The exact constructor program samples the original identity and prekey once, creates the original private KEM handle once, allocates its physical owner once and appends the complete original owner. -/
noncomputable def program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK)
      (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) := do
  let identity ← simulateQ createCoins PqxdhJointIdentity.sampleSeed
  let prekey ← simulateQ createCoins PqxdhJointGapDh.sampleScalar
  let born ← (RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inr (.inr (.inl .create)))
  let worldOwner ← (RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl (.inr (.appendOwner keyId edPin .fresh)))
  pure (.ok (some owners.length), owners ++ [RegistrationNativeBeaconBirth.owner setup source
    (RegistrationNativeBeaconCreateProgram.pin edPin mlPin keyId) identity prekey born worldOwner])

private theorem sample_raw_run {Auxiliary : Type}
    (work : ProbComp A) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativeBeaconFrontend.sample work :
      RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary A).run owners).run environment) =
      (fun value => ((value, owners), environment)) <$> simulateQ createCoins work := by
  induction work using OracleComp.inductionOn generalizing owners environment with
  | pure value => rfl
  | query_bind query next ih =>
      simp only [RegistrationNativeBeaconFrontend.sample, simulateQ_bind, simulateQ_spec_query,
        RegistrationNativeBeaconFrontend.effect, StateT.run_bind, StateT.run_lift,
        bind_pure_comp, map_bind, bind_map_left, createCoins]
      apply bind_congr
      intro value
      exact ih value owners environment

section Native
variable {m : Type → Type} [Monad m] [LawfulMonad m] {Auxiliary : Type}

private theorem sample_run (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (work : ProbComp A) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.sample work :
        RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary A)).run owners).run environment =
      (fun value => ((value, owners), environment)) <$> simulateQ implementation (simulateQ createCoins work) := by
  change simulateQ implementation (((RegistrationNativeBeaconFrontend.sample work :
    RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary A).run owners).run environment) = _
  rw [sample_raw_run, simulateQ_map]

private theorem kem_run (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (query : (RegistrationNativeKemInterface.Spec RegistrationNativeKemInterface.OtherSpec KemSK).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.kem query :
        RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary _)).run owners).run environment =
      (fun value => ((value, owners), environment)) <$> implementation (.inr query) := by
  change simulateQ implementation (((RegistrationNativeBeaconFrontend.kem query :
    RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary _).run owners).run environment) = _
  simp only [RegistrationNativeBeaconFrontend.kem,
    StateT.run_lift, bind_pure_comp, StateT.run_map, simulateQ_map, simulateQ_spec_query, Functor.map_map]
  rfl

/-- The complete native Create run equals the exact owner-only query program followed by its unchanged supplied native environment, for arbitrary lawful effectful query interpretation. Underlying backend state and effects remain in that same monad. -/
theorem program_run (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativePlatformGenericBundle.liftLegacy implementation
      (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId :
        RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary _)).run owners).run environment =
      (fun result => (result, environment)) <$> simulateQ implementation (program setup edPin mlPin keyId owners) := by
  rw [RegistrationNativeBeaconCreateLift.create]
  simp only [RegistrationNativeBeaconCreateLift.prepared, bind_assoc, pure_bind]
  simp only [StateT.run_bind, sample_run, kem_run,
    program, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    map_bind, bind_map_left, map_pure]
  apply bind_congr
  intro identity
  apply bind_congr
  intro prekey
  apply bind_congr
  intro born
  exact RegistrationNativeBeaconCreateEntry.register_run implementation setup edPin keyId
    ⟨RegistrationNativeBeaconCreateProgram.pin edPin mlPin keyId, identity, prekey⟩ born owners environment

end Native

section Component
variable {P : Type}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- The actual owner-only constructor program restores its complete original owner result and native Word marginal through the literal trusted callbacks, with only incoming local Prefix. -/
theorem program_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ (trusted setup checks representation created selected pairs publicKey challenge)
            (program setup edPin mlPin keyId owners)).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH setup checks representation created
          selected pairs publicKey challenge) (program setup edPin mlPin keyId owners)).run
            (projectState key ctx.2.cache before)) :=
  trusted_program_source setup checks representation created selected pairs publicKey challenge
    decode ctxCrypto key crypto world stop direction ordinal (program setup edPin mlPin keyId owners) before ctx held

/-- Every actual supported constructor owner program derives its full reached combined prefix from the same callback results, without a caller source, syntax, scope or poststate certificate. -/
theorem program_prefix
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
    PrefixInv key result.2 result.1.2 :=
  trusted_program_prefix setup checks representation created selected pairs publicKey challenge
    decode ctxCrypto key crypto world stop direction ordinal (program setup edPin mlPin keyId owners) before ctx held result supported

end Component

/-- Permitted creation syntax consists of original ambient coins, private KEM creation and the exact physical fresh-owner append. -/
def QueryAllowed (edPin : Array U8 32#usize) (keyId : U64)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain) : Prop :=
  (∃ coin, query = .inl (.inl coin)) ∨ query = .inr (.inr (.inl .create)) ∨
    query = .inl (.inr (.appendOwner keyId edPin .fresh))

private theorem coin_queries (edPin : Array U8 32#usize) (keyId : U64) (work : ProbComp A) :
    AllQueriesSatisfy (simulateQ (createCoins (n := n) (KemSK := KemSK)) work) (QueryAllowed (n := n) (KemSK := KemSK) edPin keyId) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query continuation ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      apply allQueriesSatisfy_bind
      · exact (allQueriesSatisfy_query_iff _ _).mpr (Or.inl ⟨query, rfl⟩)
      · exact ih

/-- The actual constructor program internally supplies its exact non-hash, non-secret-read syntax certificate at every owner list, with no caller program or scope hypothesis. -/
theorem program_queries (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) :
    AllQueriesSatisfy (program (n := n) setup edPin mlPin keyId owners) (QueryAllowed (n := n) (KemSK := KemSK) edPin keyId) := by
  rw [program]
  apply allQueriesSatisfy_bind (coin_queries edPin keyId PqxdhJointIdentity.sampleSeed)
  intro identity
  apply allQueriesSatisfy_bind (coin_queries edPin keyId PqxdhJointGapDh.sampleScalar)
  intro prekey
  apply allQueriesSatisfy_bind
  · exact (allQueriesSatisfy_query_iff _ _).mpr (Or.inr (Or.inl rfl))
  · intro born
    apply allQueriesSatisfy_bind
    · exact (allQueriesSatisfy_query_iff _ _).mpr (Or.inr (Or.inr rfl))
    · intro worldOwner
      exact allQueriesSatisfy_pure _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program includes [
  BeaconcryptCore.Computational.PqxdhJointIdentity.sampleSeed,
  BeaconcryptCore.Computational.PqxdhJointGapDh.sampleScalar]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program includes [
  BeaconcryptCore.Computational.RegistrationNativeBeaconBirth.owner,
  BeaconcryptCore.Computational.RegistrationNativeBeaconCreateProgram.pin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.createH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_run includes [
  BeaconcryptCore.Computational.RegistrationNativeBeaconCreateLift.create,
  BeaconcryptCore.Computational.RegistrationNativeBeaconCreateEntry.register_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_program_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_queries includes [
  OracleComp.allQueriesSatisfy_bind,
  OracleComp.allQueriesSatisfy_query_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH]
