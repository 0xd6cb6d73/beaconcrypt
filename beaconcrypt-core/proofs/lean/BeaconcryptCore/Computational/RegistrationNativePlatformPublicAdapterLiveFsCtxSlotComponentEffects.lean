-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotEffects

/-! Actual raw capabilities and charged World effects contain no selected sealing query. Their internally derived syntax certificates permit exact component interpretation of the existing full source laws, retaining all seed/owner/install/hash branches, original charges and complete reached Record/CTX states. Generic syntax helpers are local interfaces; concrete endpoint statements supply the actual certificates internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- A local syntax restriction excludes only the selected seal; every actual cell query and other CTX request remains available. -/
def NonsealQuery (query : ServiceSpec.Domain) : Prop :=
  match query with
  | .inl _ => True
  | .inr request => ∀ input, request ≠ .inl (.inl (.inr (.inr input)))

private theorem nonseal_query_eq
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : ServiceSpec.Domain) (allowed : NonsealQuery query) :
    simulateQ (Component.source decode ctxCrypto key)
      (evaluateCells crypto world stop direction ordinal query) =
    simulateQ (Known.source true decode ctxCrypto key)
      (evaluateCells crypto world stop direction ordinal query) := by
  cases query with
  | inl query =>
      change simulateQ (Component.source decode ctxCrypto key)
        (simulateQ Known.coin (implementation crypto world stop direction ordinal query)) =
        simulateQ (Known.source true decode ctxCrypto key)
          (simulateQ Known.coin (implementation crypto world stop direction ordinal query))
      funext before
      change (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ Known.coin (implementation crypto world stop direction ordinal query))).run before =
        (simulateQ (Known.source true decode ctxCrypto key)
          (simulateQ Known.coin (implementation crypto world stop direction ordinal query))).run before
      rw [Component.coin_program_source, Known.coin_program_source]
  | inr query =>
      change simulateQ (Component.source decode ctxCrypto key) (Known.Spec.query query) =
        simulateQ (Known.source true decode ctxCrypto key) (Known.Spec.query query)
      simp only [simulateQ_spec_query]
      exact nonseal_eq decode ctxCrypto key query allowed

/-- Exact component/checked interpretation transfers a certified local syntax fragment while retaining every changing source coordinate. -/
theorem nonseal_program_eq {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp ServiceSpec A) (allowed : AllQueriesSatisfy work NonsealQuery) :
    simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) work) =
    simulateQ (Known.source true decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) work) := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure]
  | query_bind query work ih =>
      obtain ⟨head, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp allowed
      simp only [simulateQ_bind, simulateQ_spec_query]
      rw [nonseal_query_eq decode ctxCrypto key crypto world stop direction ordinal query head]
      apply bind_congr
      intro reply
      exact ih reply (tail reply)

private theorem ambient_queries {A : Type} (work : ProbComp A) :
    AllQueriesSatisfy (simulateQ ctxQueries (simulateQ Known.coin work)) NonsealQuery := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, allQueriesSatisfy_pure]
  | query_bind query work ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, Known.coin, ctxQueries]
      exact allQueriesSatisfy_bind (by simp [NonsealQuery]) ih


private theorem sampled_queries {n : Nat} {A : Type} (work : ProbComp A) (before : RecordState n) :
    AllQueriesSatisfy ((sampled work).run before) NonsealQuery := by
  simp only [sampled, StateT.run]
  exact allQueriesSatisfy_bind (ambient_queries _) (fun _ => allQueriesSatisfy_pure _ _)

private theorem resolve_queries {n : Nat} (role : Role) (ref : KernelRef n) (before : RecordState n) :
    AllQueriesSatisfy ((resolve role ref).run before) NonsealQuery := by
  cases ref with
  | known current => exact allQueriesSatisfy_pure _ _
  | hidden slot =>
      simp only [resolve, StateT.run]
      exact allQueriesSatisfy_bind (sampled_queries _ _) (fun _ => allQueriesSatisfy_pure _ _)

/-- The actual capability AST supplies its own syntax restriction for every original pure, refusal, owner, seed-install and public-hash branch. -/
theorem capability_queries {n : Nat} (query : (CapabilitySpec n).Domain) (before : RecordState n) :
    AllQueriesSatisfy ((capability query).run before) NonsealQuery := by
  cases query with
  | peerPresent keyId | ownerPresent owner | appendOwner identifier binding phase =>
      exact allQueriesSatisfy_pure _ _
  | advanceOwner owner phase =>
      simp only [capability, StateT.run]
      split
      · split <;> exact allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_pure _ _
  | installServer keyId binding ref =>
      simp only [capability, installServerRef, StateT.run]
      split
      · exact allQueriesSatisfy_pure _ _
      · split
        · exact allQueriesSatisfy_bind (resolve_queries _ _ _) (fun _ => allQueriesSatisfy_pure _ _)
        · exact allQueriesSatisfy_pure _ _
  | installBeacon owner shell ref =>
      simp only [capability, installBeaconRef, StateT.run]
      split
      · exact allQueriesSatisfy_bind (resolve_queries _ _ _) (fun _ => allQueriesSatisfy_pure _ _)
      · exact allQueriesSatisfy_pure _ _
  | hash bytes =>
      simp only [capability, publicHash, StateT.run]
      apply allQueriesSatisfy_bind
      · simp [Known.hash, ctxQueries, NonsealQuery]
      · intro reply
        exact allQueriesSatisfy_pure _ _

/-- Every original charged effect internally supplies the same syntax fact, retaining its class charge and all actual callback branches. -/
theorem effects_queries {n : Nat} (query : (EnvEffects n).Domain) (before : RecordState n) :
    AllQueriesSatisfy ((effects query).run before) NonsealQuery := by
  cases query with
  | inl coin => exact sampled_queries _ _
  | inr request => exact capability_queries _ _

/-- Every actual raw capability retains the original reply, complete reached Record and full CTX state; its syntax certificate is derived internally. -/
theorem capability_source {n : Nat}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (CapabilitySpec n).Domain) (before : RecordState n)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.primitive.2 ctx.2.cache) :
    (fun result => ((result.1.1, projectRecord key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((capability query).run before))).run ctx =
    (fun result => (result, afterCapability query ctx result.2)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH query).run
          (projectRecord key ctx.2.cache before)) := by
  rw [nonseal_program_eq decode ctxCrypto key crypto world stop direction ordinal
    ((capability query).run before) (capability_queries query before)]
  exact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.capability_source true decode ctxCrypto key crypto world stop direction ordinal
    query before ctx domain

/-- Every actual World effect retains its original precharge, complete reached Record and full CTX state without a caller query-shape or source certificate. -/
theorem effects_source {n : Nat}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (EnvEffects n).Domain) (before : RecordState n)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.primitive.2 ctx.2.cache) :
    (fun result => ((result.1.1, projectRecord key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((effects query).run before))).run ctx =
    (fun result => (result, afterEffect query ctx result.2)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH query).run
          (projectRecord key ctx.2.cache before)) := by
  rw [nonseal_program_eq decode ctxCrypto key crypto world stop direction ordinal
    ((effects query).run before) (effects_queries query before)]
  exact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects_source true decode ctxCrypto key crypto world stop direction ordinal
    query before ctx domain

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.NonsealQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.NonsealQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.nonseal_program_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.nonseal_program_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.nonseal_program_eq includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.nonseal_eq,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.nonseal_program_eq,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.capability_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.nonseal_program_eq,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_queries excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source]
