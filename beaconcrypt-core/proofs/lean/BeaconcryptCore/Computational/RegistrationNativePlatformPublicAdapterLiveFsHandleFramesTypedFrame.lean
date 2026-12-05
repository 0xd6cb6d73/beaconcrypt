-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesLowSource
/-! The five actual typed frame callbacks preserve the exact reference fields needed by the opaque invariant. The property follows from actual callbacks and composes through the original raw program. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)

theorem typed_reference_frame (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (frame : TypedFrame query)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((typedH cfg index exposed query).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  cases query with
  | inl coin =>
      simp only [typedH, lift_observed_run, support_map] at supported
      obtain ⟨actual, reached, rfl⟩ := supported
      exact trusted_query_frame cfg (.inl (.inl coin)) before.2 actual reached
  | inr command =>
      cases command with
      | create edPin mlPin keyId =>
          simp only [typedH, lift_observed_run, support_map] at supported
          obtain ⟨actual, reached, rfl⟩ := supported
          exact beacon_trusted_frame cfg (RegistrationNativeBeaconFrontend.create cfg.setup source edPin mlPin keyId)
            before.2 actual reached
      | bundle owner =>
          simp only [typedH, lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
          obtain ⟨actual, reached, rfl⟩ := supported
          exact bundle_frame cfg owner before.2 actual reached
      | hmac key message =>
          simp only [typedH, StateT.run_pure, mem_support_pure_iff] at supported
          subst result
          exact referenceFrame_refl before.2
      | hash bytes =>
          simp only [typedH, lift_observed_run, support_map] at supported
          obtain ⟨actual, reached, rfl⟩ := supported
          exact trusted_query_frame cfg (.inl (.inr (.hash bytes))) before.2 actual reached
      | _ => cases frame

theorem typed_program_frame (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value)
    (safe : work.AllQueriesSatisfy TypedFrame)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ (typedH cfg index exposed) work).run before)) :
    ReferenceFrame before.2 result.2.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      subst result
      exact referenceFrame_refl before.2
  | query_bind query next ih =>
      obtain ⟨head, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, later⟩ := supported
      exact referenceFrame_trans before.2 actual.2.2 result.2.2
        (typed_reference_frame cfg index exposed query head before actual first)
        (ih actual.1 (tail actual.1) actual.2 later)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_reference_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_reference_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.typed_program_frame
