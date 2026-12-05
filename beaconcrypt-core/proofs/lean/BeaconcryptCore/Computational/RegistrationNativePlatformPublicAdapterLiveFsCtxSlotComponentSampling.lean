-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentInitialClientEvent

/-! Actual ambient probability work embeds in the existing CTX coin branch. Its original adaptive draws/results are preserved with the whole cache and selected/known histories unchanged; this supplies startup/context sampling before the same compiled client without any selected key argument or new primitive. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling
open CtxRomAuth AdaptiveCtxReceive

/-- The literal already-existing ambient coin branch of the target interface. -/
def coin : QueryImpl unifSpec (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) :=
  fun query => AdaptiveCtxDynamicKnownKeys.Spec.query (.inl (.inl (.inl query)))

/-- The SAME original adaptive probability computation, with no selected key or evaluator argument. -/
def sample {Result : Type} (work : ProbComp Result) : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Result :=
  simulateQ coin work

/-- Literal Known compilation of one ambient draw keeps the actual allocation counter. -/
theorem compile_coin (query : unifSpec.Domain) (next : Nat) :
    (simulateQ Known.compiler (Known.coin query)).run next =
      (fun value => (value, next)) <$> coin query := by
  rfl

/-- Entire adaptive ambient programs keep the SAME counter and complete raw result, with no known-history allocation. -/
theorem compile_program {Result : Type} (work : ProbComp Result) (next : Nat) :
    (simulateQ Known.compiler (simulateQ Known.coin work)).run next =
      (fun value => (value, next)) <$> sample work := by
  induction work using OracleComp.inductionOn generalizing next with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, sample, map_pure]
  | query_bind query continuation ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, compile_coin,
      bind_map_left, ih, sample, map_bind]

/-- Every actual adaptive ambient draw/result preserves the ENTIRE selected/known/cache source state under the unfiltered component. -/
theorem sample_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    {Result : Type} (work : ProbComp Result) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key)
      (sample work)).run before = (fun value => (value, before)) <$> work := by
  have actual := Component.program_run decode crypto key (simulateQ Known.coin work) 0 before
  rw [Component.coin_program_source, compile_program] at actual
  have projected := congrArg (fun computation => (fun result => (result.1, result.2.2)) <$> computation) actual.symm
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map, Function.comp_def, id_map'] using projected

/-- Actual sampled startup/context data is passed unchanged to the SAME adaptive suffix at the SAME entire source state. No suffix/body/source premise is needed. -/
theorem prefix_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    {Input Result : Type} (work : ProbComp Input)
    (suffix : Input → OracleComp AdaptiveCtxDynamicKnownKeys.Spec Result)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key)
      (sample work >>= suffix)).run before =
      (do let value ← work
          (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key)
            (suffix value)).run before) := by
  simp only [simulateQ_bind, StateT.run_bind, sample_source, bind_map_left]

/-- Sampling preserves original pure outcomes structurally. -/
theorem sample_pure {Result : Type} (value : Result) : sample (pure value) = pure value :=
  simulateQ_pure coin value

/-- Sampling preserves original adaptive bind structure; the suffix can depend on the SAME actual sampled data. -/
theorem sample_bind {Input Result : Type} (work : ProbComp Input) (suffix : Input → ProbComp Result) :
    sample (work >>= suffix) = sample work >>= fun value => sample (suffix value) :=
  simulateQ_bind coin work suffix

/-- Every actual ambient sample supplies original support and unchanged COMPLETE source state internally for its reached continuation. -/
theorem sample_supported (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    {Result : Type} (work : ProbComp Result) (before : AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : Result × AdaptiveCtxDynamicKnownKeys.SourceState)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key)
      (sample work)).run before)) : result.1 ∈ support work ∧ result.2 = before := by
  rw [sample_source, support_map] at supported
  obtain ⟨value, present, rfl⟩ := supported
  exact ⟨present, rfl⟩

/-- Pure extraction of actual sampled startup data commutes structurally, retaining its entire probability computation. -/
theorem sample_map {Input Result : Type} (project : Input → Result) (work : ProbComp Input) :
    sample (project <$> work) = project <$> sample work :=
  simulateQ_map coin work project

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.coin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.coin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.compile_coin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.compile_coin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.compile_program' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.compile_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.prefix_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.prefix_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_pure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_pure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_bind' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_bind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_supported
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_map' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_map

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.coin excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.compiler]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.coin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.compile_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.compile_coin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.program_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.compile_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.prefix_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_pure includes [
  simulateQ_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_bind includes [
  simulateQ_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_supported includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_map includes [
  simulateQ_map]
