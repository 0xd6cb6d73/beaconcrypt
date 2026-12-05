-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The selected component's full adaptive program is embedded into the dynamic known-key CTX interface without changing any reply, selected state, common cache or other-key history. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxSharedModes

noncomputable def embed : QueryImpl ReceiveSpec (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) :=
  fun query => AdaptiveCtxDynamicKnownKeys.Spec.query (.inl query)

def install (before : AdaptiveCtxDynamicKnownKeys.SourceState) (after : AdaptiveCtxSharedModes.State) :
    AdaptiveCtxDynamicKnownKeys.SourceState :=
  {before with selected := after.1, cache := after.2}

/-- One selected source query retains the complete selected poststate and every dynamically known component. -/
theorem query_source (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : ReceiveSpec.Domain) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key (.inl query)).run before =
      Prod.map id (install before) <$> (targetImpl real decode crypto key query).run (before.selected, before.cache) := by
  rw [AdaptiveCtxSharedModes.target_run]
  simp only [AdaptiveCtxDynamicKnownKeys.sourceImpl, StateT.run, bind_pure_comp, Functor.map_map, Prod.map_def, id_eq, install]

/-- Every adaptive selected program uses exactly the same source calls and common-cache schedule. -/
theorem program_source {Result : Type} (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp ReceiveSpec Result) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key) (simulateQ embed work)).run before =
      Prod.map id (install before) <$>
        (simulateQ (targetImpl real decode crypto key) work).run (before.selected, before.cache) := by
  have compiled : AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key ∘ₛ embed =
      (fun query => AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key (.inl query)) := by
    funext query
    simp only [QueryImpl.compose, embed, simulateQ_spec_query]
  rw [← QueryImpl.simulateQ_compose, compiled]
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]; rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    have called := query_source real decode crypto key query before
    rw [called]
    simp only [bind_map_left]
    apply bind_congr
    intro result
    rw [ih]
    simp only [Prod.map_def, id_eq, install]

/-- Projecting the selected component retains the entire canonical nonce/seal/raw-attempt history as well as its cache. -/
theorem canonical_source {Result : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp ReceiveSpec Result) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    Prod.map id (fun after => canonicalProjection (after.selected, after.cache)) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key) (simulateQ embed work)).run before =
      (simulateQ (AdaptiveCtxCanonical.canonicalImpl decode crypto key) work).run
        (canonicalProjection (before.selected, before.cache)) := by
  rw [program_source, Functor.map_map]
  simpa only [Prod.map_def, id_eq, install] using
    AdaptiveCtxSharedModes.real_schedule decode crypto key work (before.selected, before.cache)

#guard_full_output_values program_source includes [query_source, AdaptiveCtxSharedModes.target_run]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.embed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.embed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.install' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.canonical_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.canonical_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.canonical_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.program_source, BeaconcryptCore.Computational.AdaptiveCtxSharedModes.real_schedule]
