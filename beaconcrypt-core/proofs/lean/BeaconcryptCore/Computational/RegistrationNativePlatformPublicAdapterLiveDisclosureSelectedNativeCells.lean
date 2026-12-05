-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCells
/-! The dynamic ordinary native compiler forwards KDF calls to the SAME canonical full76 cell interface as the actual initial/native shared source compiler. At any fixed prior it is exactly the existing complete dynamic compiler, preserving every writer/allocation effect and persistent P. This free AST reification neither replaces the hidden joint table nor proves selected relevance or independence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCells
open PqxdhJointKdfGame RawCtxSelectedParentTable
open AdaptiveCtxDynamicKnownKeys (SourceState sourceImpl)
open AdaptiveCtxReceive (RawDecoder)
variable {P E A : Type}

abbrev Spec := AdaptiveCtxDynamicKnownKeys.Spec + PqxdhJointKdf.JointKdfRO

noncomputable def left : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (OracleComp Spec) := fun query => Spec.query (.inl query)

noncomputable def compile (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxMixedOwner.NativeSpec (StateT P (OracleComp Spec))
  | .inl request => StateT.lift (RawCtxKdfRequestTable.fullResponse <$> Spec.query (.inr (RawCtxKdfRequestTable.address request)))
  | query => QueryImpl.mapStateTBase left (RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source reserve) query

noncomputable def lower (prior : Prior) : QueryImpl Spec (OracleComp AdaptiveCtxDynamicKnownKeys.Spec)
  | .inl query => AdaptiveCtxDynamicKnownKeys.Spec.query query
  | .inr address => pure (prior address)

private theorem left_program (prior : Prior) (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A) :
    simulateQ (lower prior) (simulateQ left work) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, left, lower, ih]

/-- Every KDF leaf uses exactly the canonical shared initial/native compiler's full76 cell; every other source leaf remains the actual original dynamic writer/allocator tree. -/
theorem query_prior (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior)
    (query : RawCtxMixedOwner.NativeSpec.Domain) (previous : P) :
    simulateQ (lower prior) ((compile source reserve query).run previous) =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.compile source reserve prior query).run previous := by
  cases query with
  | inl request =>
    simp only [compile, StateT.run_lift, StateT.run_pure, bind_pure_comp,
      simulateQ_map, simulateQ_spec_query, lower, map_pure,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.compile]
    rfl
  | inr query =>
    simp only [compile, QueryImpl.mapStateTBase, StateT.run, StateT.mk,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.compile]
    exact left_program prior _

/-- Complete adaptive ordinary source work uses the same shared cell interface while preserving the ENTIRE dynamic allocator/writer poststate at any fixed prior. -/
theorem program_prior (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior)
    (work : OracleComp RawCtxMixedOwner.NativeSpec A) (previous : P) :
    simulateQ (lower prior) ((simulateQ (compile source reserve) work).run previous) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.compile source reserve prior) work).run previous := by
  induction work using OracleComp.inductionOn generalizing previous with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      query_prior, ih]

noncomputable def shared (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.Leaf (OracleComp Spec)) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.Spec (OracleComp Spec)
  | .inl query => other query
  | .inr address => Spec.query (.inr address)

/-- The actual shared source compiler and dynamic ordinary cell leaf are the SAME free lookup, under arbitrary interpretation of every unused noncell source primitive. -/
theorem shared_kdf (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (other : QueryImpl RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.Leaf (OracleComp Spec))
    (request : ratchet.SymmetricRatchetKdfRequest) (previous : P) :
    simulateQ (shared other)
      (RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.compile (.inr (.inl request))) =
      Prod.fst <$> ((compile source reserve (.inl request)).run previous) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalSymmetricCells.compile, simulateQ_map,
    simulateQ_spec_query, shared, compile, StateT.run_lift, bind_pure_comp,
    Functor.map_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCells.query_prior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCells.query_prior

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCells.program_prior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCells.program_prior

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCells.shared_kdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCells.shared_kdf
