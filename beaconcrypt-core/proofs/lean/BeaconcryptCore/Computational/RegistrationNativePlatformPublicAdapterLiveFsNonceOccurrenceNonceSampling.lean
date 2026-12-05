-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceNonceJournal

/-! The literal sampling compiler forwards its actual coins and retains the entire selected source state and private reuse flag. Startup, preparation and World draws therefore preserve their entering journal invariant without resampling, resets or a sampling budget. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys (SourceState Spec)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
variable {A B : Type}

/-- Every actual sampling coin keeps the SAME whole source state and outer reuse flag. -/
theorem nonce_sampling_coin (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : unifSpec.Domain) (before : SourceState × Bool) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
      (Sampling.coin query)).run before =
      (fun value => (value, before)) <$> (unifSpec.query query : ProbComp _) := by
  have component := Sampling.sample_source decode crypto key (unifSpec.query query) before.1
  simp only [Sampling.sample, simulateQ_spec_query, Sampling.coin] at component
  simp only [Sampling.coin, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered, StateT.run]
  simp only [StateT.run] at component
  rw [component]
  simp only [Functor.map_map, RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.stamp,
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.reused, Bool.or_false, Prod.mk.eta]

/-- Arbitrary actual ProbComp sampling retains the entire entering source/flag pair on its SAME result. -/
theorem nonce_sampling_sample (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : ProbComp A) (before : SourceState × Bool) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
      (Sampling.sample work)).run before = (fun value => (value, before)) <$> work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [Sampling.sample, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query rest ih =>
    simp only [Sampling.sample, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    rw [nonce_sampling_coin]
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
    apply congrArg (fun next => (unifSpec.query query : ProbComp _) >>= next)
    funext value
    simpa only [bind_pure_comp] using ih value before

/-- The actual sampled prefix executes once before the continuation at the SAME unchanged source/flag. -/
theorem nonce_sampling_prefix (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : ProbComp A) (suffix : A → OracleComp Spec B) (before : SourceState × Bool) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
      (Sampling.sample work >>= suffix)).run before =
      (do let value ← work
          (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
            (suffix value)).run before) := by
  rw [simulateQ_bind, StateT.run_bind, nonce_sampling_sample]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]

/-- Actual supported sampled outputs retain both their original whole value and complete entering source/flag. -/
theorem nonce_sampling_supported (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : ProbComp A) (before : SourceState × Bool) (result : A × (SourceState × Bool))
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
      (Sampling.sample work)).run before)) :
    result.1 ∈ support work ∧ result.2 = before := by
  rw [nonce_sampling_sample, support_map] at supported
  obtain ⟨value, valueSupported, rfl⟩ := supported
  exact ⟨valueSupported, rfl⟩
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_sample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_sample

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_supported

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_coin includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.sample_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_sample includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_coin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_prefix includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_sample]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_supported includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.nonce_sampling_sample]
