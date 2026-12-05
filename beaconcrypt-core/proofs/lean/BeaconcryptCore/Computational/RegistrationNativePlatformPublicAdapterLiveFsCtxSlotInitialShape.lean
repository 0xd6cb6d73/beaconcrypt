-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialCoins

/-! Actual first-record source syntax permits only original ambient coins and the seal request of its own opaque material/context. These certificates are derived from the literal client and its callback programs, rather than supplied by the caller as a whole-method condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)

/-- The material constructor alone fixes the literal selected or known seal request. -/
def sealQuery (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (plaintext : List UInt8) :
    Known.Spec.Domain :=
  match material with
  | .hidden nonce => .inl (.inl (.inr (.inr ⟨nonce, context, plaintext⟩)))
  | .known value => .inr ⟨RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownKey value, decode,
      .inl (.inr (.inr ⟨RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce value, context, plaintext⟩))⟩

/-- The permitted syntax contains only ambient coins and this actual material/context seal at arbitrary prepared plaintext. -/
def QueryAllowed (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (query : Known.Spec.Domain) : Prop :=
  (∃ coin, query = .inl (.inl (.inl coin))) ∨ ∃ plaintext, query = sealQuery decode material context plaintext

/-- Actual material sealing internally supplies its syntactic query certificate. -/
theorem material_queries (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (plaintext : List UInt8) :
    AllQueriesSatisfy (Material.sealingCall decode material context plaintext) (QueryAllowed decode material context) := by
  cases material with
  | hidden nonce =>
      rw [Material.sealingCall]
      exact (allQueriesSatisfy_query_iff _ _).mpr (Or.inr ⟨plaintext, rfl⟩)
  | known value =>
      rw [Material.sealingCall, Known.sealCall]
      exact (allQueriesSatisfy_query_iff _ _).mpr (Or.inr ⟨plaintext, rfl⟩)

/-- Arbitrary original probabilistic callbacks internally supply only the ambient branch of the certificate. -/
theorem coin_queries {A : Type} (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (work : ProbComp A) :
    AllQueriesSatisfy (simulateQ Known.coin work) (QueryAllowed decode material context) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query continuation ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      apply allQueriesSatisfy_bind
      · exact (allQueriesSatisfy_query_iff _ _).mpr (Or.inl ⟨query, rfl⟩)
      · exact ih


/-- The actual typed seal and original writer internally derive the permitted-query certificate at every incoming P. -/
theorem sealing_queries {K P : Type} (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : Slice U8) (before : P) :
    AllQueriesSatisfy ((sealing decode writer value plaintext).run before)
      (QueryAllowed decode value.material (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)) := by
  simp only [sealing, Material.initialSeal, StateT.run]
  apply allQueriesSatisfy_bind (material_queries decode value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value) _)
  intro reply
  cases reply with
  | none => exact allQueriesSatisfy_pure _ _
  | some record =>
      exact coin_queries decode value.material
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value) _

/-- Every original allocation and writer branch of the literal client supplies the certificate internally, including failure, divergence and refusal. -/
theorem client_queries {K P E : Type} (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) (before : P) :
    AllQueriesSatisfy ((client decode allocation writer value).run before)
      (QueryAllowed decode value.material (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)) := by
  simp only [client, prepare, StateT.run]
  cases prepared : RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext value.context with
  | Single bytes => exact sealing_queries decode writer value bytes before
  | Prefixed header application =>
      apply allQueriesSatisfy_bind (coin_queries decode value.material
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value) _)
      intro allocated
      rcases allocated with ⟨result, reached⟩
      cases result with
      | fail error => exact allQueriesSatisfy_pure _ _
      | div => exact allQueriesSatisfy_pure _ _
      | ok optional =>
          cases optional with
          | none => exact allQueriesSatisfy_pure _ _
          | some bytes => exact sealing_queries decode writer value bytes reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.QueryAllowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.QueryAllowed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.material_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.material_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.material_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.coin_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealQuery excludes [
  _root_.Pqxdh.Crypto.aeadSeal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
