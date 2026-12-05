-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative
/-! A native comparison backend changes only the private full-response lookup. Every other native leaf uses the exact current cache-free ordinary compiler and original dynamic allocator. Its production specialization is the literal existing KnownNative compiler; no caller equality or new KDF security assumption is introduced. This backend is mathematical comparison context, not the hidden-key executable World compiler. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile
open PqxdhJointKdfGame RawCtxSelectedParentTable
open AdaptiveCtxDynamicKnownKeys AdaptiveCtxReceive
variable {P E A : Type}

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl

noncomputable def compile (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior) :
    QueryImpl RawCtxMixedOwner.NativeSpec (StateT P (OracleComp Spec))
  | .inl request => pure (RawCtxFunctionalFamily.execute prior request)
  | query => RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source reserve query

noncomputable def interpreted (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior)
    (key : PqxdhSecretInputKdf.RootOutput) (decode : RawDecoder) :
    QueryImpl RawCtxMixedOwner.NativeSpec (StateT (P × SourceState) ProbComp) :=
  ((sourceImpl true decode source.crypto key).mapStateTBase (compile source reserve prior)).flattenStateT

def project (before : P × SourceState) : P × CtxRomAuth.CtxRO.QueryCache := (before.1, before.2.cache)

/-- The exact current compiler source law holds for every native leaf under the same retained private response; all other dynamic native effects and P/cache remain literal. -/
theorem query_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior)
    (key : PqxdhSecretInputKdf.RootOutput) (decode : RawDecoder)
    (query : RawCtxMixedOwner.NativeSpec.Domain) (before : P × SourceState) :
    Prod.map id project <$> (interpreted source reserve prior key decode query).run before =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve prior query).run (project before) := by
  cases query with
  | inl request =>
    simp only [interpreted, compile, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native,
      StateT.run, StateT.mk, pure_apply, simulateQ_pure, map_pure, project, Prod.map, id_eq]
  | inr query =>
    exact RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.query_source source key decode reserve (.inr query) before

/-- Every adaptive native comparison program retains its entire result and actual platform/shared-cache state under the same private full-response lookup. -/
theorem program_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior)
    (key : PqxdhSecretInputKdf.RootOutput) (decode : RawDecoder)
    (work : OracleComp RawCtxMixedOwner.NativeSpec A) (before : P × SourceState) :
    Prod.map id project <$> (simulateQ (interpreted source reserve prior key decode) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve prior) work).run (project before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ project (query_source source reserve prior key decode) work before

/-- The saved free comparison program has exactly the current native reply and P/cache marginal under its actual component interpretation. -/
theorem compiled_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (prior : Prior)
    (key : PqxdhSecretInputKdf.RootOutput) (decode : RawDecoder)
    (work : OracleComp RawCtxMixedOwner.NativeSpec A) (previous : P) (before : SourceState) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode source.crypto key)
        ((simulateQ (compile source reserve prior) work).run previous)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve prior) work).run
        (previous, before.cache) := by
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  have actual := program_source source reserve prior key decode work (previous, before)
  simp only [Functor.map_map, interpreted, project] at actual ⊢
  convert actual using 1
  congr 1


/-- A production private lookup reduces internally to the literal original cache-free dynamic ordinary compiler. -/
theorem production (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    compile source reserve (PqxdhJointKdf.productionStream source.crypto) =
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source reserve := by
  funext query
  cases query with
  | inl request =>
    simp only [compile, RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile,
      PqxdhServerAuthCtxAmbient.native]
    rfl
  | inr query => rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.compiled_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.compiled_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNativeCompile.production
