-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceRecordFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-! Actual coin, Create, Bundle, HMAC and hash callbacks copy root observations. The unchanged raw parser issues only those certified typed operations, and accepted concrete frame proofs retain all private reference fields. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)

theorem typed_frame_observed (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (frame : RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.TypedFrame query)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((typedH cfg index exposed query).run before)) : result.2.1 = before.1 := by
  cases query with
  | inl coin =>
      simp only [typedH, lift_observed_run, support_map] at supported
      obtain ⟨actual, _reached, rfl⟩ := supported
      rfl
  | inr command =>
      cases command with
      | create edPin mlPin keyId | hash bytes =>
          simp only [typedH, lift_observed_run, support_map] at supported
          obtain ⟨actual, _reached, rfl⟩ := supported
          rfl
      | bundle owner =>
          simp only [typedH, lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
          obtain ⟨actual, _reached, rfl⟩ := supported
          rfl
      | hmac key message =>
          simp only [typedH, StateT.run_pure, mem_support_pure_iff] at supported
          exact supported.symm ▸ rfl
      | _ => cases frame

theorem typed_frame_program_observed {Value : Type}
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value)
    (safe : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.TypedFrame)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ (typedH cfg index exposed) work).run before)) :
    result.2.1 = before.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ rfl
  | query_bind query next ih =>
      obtain ⟨head, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, rest⟩ := supported
      exact (ih actual.1 (tail actual.1) actual.2 result rest).trans
        (typed_frame_observed cfg index exposed query head before actual first)

/-- The actual raw parser supplies its own frame certificate and preserves complete reached private fields on all outcomes. -/
theorem low_frame_fields (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (belongs : queryClass (.low parsed query) = .frames) (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support ((lowH cfg index parsed query).run before)) :
    ReceiptProgress index ([], before) (result.1.2, result.2) ∧
      result.2.1.1.server.sessions = before.1.1.server.sessions := by
  simp only [lowH, runObservedH, StateT.run, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  have certificate := RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.raw_frame_syntax parsed query belongs
  have frame := RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_program_frame cfg index _ _ certificate ([], before) actual first
  have observed := typed_frame_program_observed cfg index _ _ certificate ([], before) actual first
  exact ⟨receiptProgress_frame index ([], before) actual.2 frame observed, frame.sessions⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.typed_frame_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.typed_frame_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.typed_frame_program_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.typed_frame_program_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_frame_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_frame_fields
