-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash
/-! The actual one-key reduction retains the whole unchanged known-key/public-history state through the initial record. Its concrete source tree contains only forwarded coins and one selected seal; the zero public-hash bill is derived from that exact tree. This joins the public record compiler to the existing ordinary CTX reduction without a source-execution premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordReduction
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys (ReductionState)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler (Source Allowed receive record_safe)
variable {A P E : Type}

private theorem wrapped_source (crypto : Pqxdh.Crypto) (work : OracleComp Source A)
    (allowed : AllQueriesSatisfy work Allowed)
    (hashFree : AllQueriesSatisfy work (fun query => ¬AdaptiveCtxDynamicKnownBounds.HashRoute query)) (before : ReductionState) :
    AdaptiveCtxDynamicKnownKeys.wrapped crypto work before =
      (fun value => (value,before)) <$> receive work allowed := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    change pure (value,before) = (fun value => (value,before)) <$> (pure value : OracleComp ReceiveSpec A)
    simp only [map_pure]
  | query_bind query next ih =>
    have nextAllowed := ((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2
    have nextHashFree := ((allQueriesSatisfy_query_bind_iff _ _ _).mp hashFree).2
    have allowedQuery := ((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1
    have noHash := ((allQueriesSatisfy_query_bind_iff _ _ _).mp hashFree).1
    rcases query with ((coin | (hash | input)) | raw) | known
    · change (do
        let reply ← ReceiveSpec.query (.inl (.inl coin))
        AdaptiveCtxDynamicKnownKeys.wrapped crypto (next reply) before : OracleComp ReceiveSpec (A × ReductionState)) =
          (fun value => (value,before)) <$> (do
            let reply ← ReceiveSpec.query (.inl (.inl coin))
            receive (next reply) (nextAllowed reply) : OracleComp ReceiveSpec A)
      rw [map_bind]
      exact bind_congr fun reply => ih reply (nextAllowed reply) (nextHashFree reply) before
    · exact False.elim (noHash trivial)
    · change (do
        let reply ← ReceiveSpec.query (.inl (.inr (.inr input)))
        AdaptiveCtxDynamicKnownKeys.wrapped crypto (next reply) before : OracleComp ReceiveSpec (A × ReductionState)) =
          (fun value => (value,before)) <$> (do
            let reply ← ReceiveSpec.query (.inl (.inr (.inr input)))
            receive (next reply) (nextAllowed reply) : OracleComp ReceiveSpec A)
      rw [map_bind]
      exact bind_congr fun reply => ih reply (nextAllowed reply) (nextHashFree reply) before
    · exact False.elim allowedQuery
    · exact False.elim allowedQuery

/-- The literal complete initial record has the same ordinary one-key query tree, retaining all known histories and selected public-history state unchanged. -/
theorem record_source (crypto : Pqxdh.Crypto)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (previous : P) (before : ReductionState) :
    AdaptiveCtxDynamicKnownKeys.wrapped crypto
      ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed).run previous) before =
      (fun value => (value,before)) <$> receive
        ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed).run previous)
        (record_safe allocation writer initial placeholder nonce seed previous) := by
  apply wrapped_source
  classical
  apply (isQueryBoundP_zero_iff _ _).mp
  simpa only [not_not] using RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.record allocation writer initial placeholder nonce seed previous

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordReduction

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordReduction.record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordReduction.record_source
