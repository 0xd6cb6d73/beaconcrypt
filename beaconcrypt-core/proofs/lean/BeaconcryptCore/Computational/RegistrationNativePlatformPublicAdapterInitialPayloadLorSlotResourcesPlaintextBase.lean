-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds
import BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates
import BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownBounds
/-! Source-representable selected plaintext and cumulative byte accounting. Repeated selected submissions are charged again, including nonce-rejected attempts; no uniqueness premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open AdaptiveCtxDynamicKnownBounds (PlaintextCost PlaintextBound)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post)
variable {P E X : Type}

def Sized (maximum : Nat) (query : Spec.Domain) : Prop := PlaintextCost query ≤ maximum

/-- Public-only programs carry no selected plaintext at all. -/
theorem free_sized (work : OracleComp Spec X) (maximum : Nat) (free : work.IsQueryBoundP IsPrivate 0) :
    work.AllQueriesSatisfy (Sized maximum) := by
  have noPrivate : work.AllQueriesSatisfy (fun query => ¬ IsPrivate query) :=
    (isQueryBoundP_zero_iff work _).mp (by simpa only [not_not] using free)
  apply noPrivate.mono
  intro query absent
  rcases query with ((coin | (hash | input)) | raw) | known <;>
    simp_all [Sized, PlaintextCost, AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost, IsPrivate]

/-- One current selected record client submits its actual supplied typed plaintext; writer and failure continuations add none. -/
theorem seal_client
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput)
    (maximum : Nat) (fits : input.plaintext.length ≤ maximum) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer post placeholder input).run before).AllQueriesSatisfy (Sized maximum) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client
    RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall
  change ((Spec.query (.inl (.inl (.inr (.inr input)))) >>= _) : OracleComp Spec _).AllQueriesSatisfy _
  rw [allQueriesSatisfy_query_bind_iff]
  refine ⟨fits, ?_⟩
  intro reply
  cases reply with
  | none => trivial
  | some sealed =>
    exact free_sized _ maximum (RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.coins _)

/-- Every plaintext emerging from the literal fallible prefix join is a genuine Slice, including the success branch after reservation. -/
theorem prepare
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT P (OracleComp Spec) RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result)
    (maximum : Nat) (bounded : ∀ bytes state, ((next bytes).run state).AllQueriesSatisfy (Sized maximum)) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare allocation previous plaintext next).run before).AllQueriesSatisfy (Sized maximum) := by
  cases plaintext with
  | Single bytes => exact bounded bytes before
  | Prefixed header application =>
    change (simulateQ PqxdhServerAuthCtxAmbient.coin _ >>= _ : OracleComp Spec _).AllQueriesSatisfy _
    apply allQueriesSatisfy_bind (free_sized _ maximum (RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.coins _))
    rintro ⟨reply, after⟩
    cases reply with
    | fail error | div => trivial
    | ok optional => cases optional with
      | none => trivial
      | some bytes => exact bounded bytes after

/-- Each actual initial record's joined submission has the universal source Slice cap, without a caller message-size premise. -/
theorem record
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed).run before).AllQueriesSatisfy (Sized Usize.max) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
  cases RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post initial nonce seed with
  | fail error | div => trivial
  | ok reply => cases reply with
    | Err previous => trivial
    | Ok post =>
      apply prepare
      intro plaintext state
      apply seal_client
      simpa only [TranscriptAuthParts.absSlice, List.length_map] using Slice.length_ineq plaintext

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase.Sized' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase.Sized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase.free_sized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase.free_sized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase.seal_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase.seal_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase.prepare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase.record
