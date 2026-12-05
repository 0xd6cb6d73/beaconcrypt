-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSessionCreate

/-! The actual original Bundle program supplies its permitted callback family internally. Real World and writer callbacks preserve the phase/session invariant through full adaptive work and the same reached owner/World merge, without adding a caller syntax, frame or freshness certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A E I : Type} {base : OracleSpec I}

/-- Actual platform callbacks preserve the local session invariant through their real full returned state. -/
theorem platform_atom_session_invariant (work : StateT P ProbComp A)
    (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((platformWork work).run before)) : AtomSessionInvariant result.2 := by
  have framed := platform_session_provider_frame work before result supported
  exact atom_session_frame before result.2 held framed.1 framed.2

private theorem allowed_atom_session_program {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (ServiceM n source P KemSK)) (allowed : spec.Domain → Prop)
    (steps : ∀ query, allowed query → ∀ before,
      AtomSessionInvariant before → ∀ result, result ∈ support ((implementation query).run before) →
        AtomSessionInvariant result.2)
    (work : OracleComp spec A) (queries : AllQueriesSatisfy work allowed)
    (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    AtomSessionInvariant result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | query_bind query rest ih =>
    have allowedHead := (allQueriesSatisfy_query_bind_iff _ _ _).mp queries
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact ih reply (allowedHead.2 reply) middle
      (steps query allowedHead.1 before held (reply, middle) queried) result continued

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Actual Bundle callbacks preserve the session invariant on the allowed family supplied by its original program syntax. -/
theorem bundle_handler_atom_session_invariant (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed query)
    (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer query).run before)) :
    AtomSessionInvariant result.2 := by
  rcases query with (query | query) | query
  · exact world_query_atom_session_invariant query before held result supported
  · cases allowed
  · exact platform_atom_session_invariant _ before held result supported

/-- The exact original Bundle program internally supplies every allowed query obligation, for arbitrary actual owners. -/
theorem bundle_program_atom_session_invariant (owner : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK)
    (held : AtomSessionInvariant before)
    (result : (RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer)
      ((Component.BeaconBundle.program setup owner).run owners)).run before)) :
    AtomSessionInvariant result.2 :=
  allowed_atom_session_program _ RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed
    (bundle_handler_atom_session_invariant setup checks representation created selected pairs publicKey challenge writer)
    _ (Component.BeaconBundle.program_queries setup owner owners) before held result supported

/-- Actual Bundle rejoins returned owners and World into the SAME reached native session list and provider. -/
theorem bundle_atom_session_invariant (owner : Nat) (before : State n source P KemSK)
    (held : AtomSessionInvariant before)
    (result : RustM (Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge writer owner).run before)) :
    AtomSessionInvariant result.2 := by
  simp only [Component.BeaconBundle.bundle, StateT.run_bind, StateT.run_map, get_native_run,
    put_native_run, pure_bind, map_pure, bind_pure_comp, support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  exact bundle_program_atom_session_invariant setup checks representation created selected pairs publicKey challenge writer
    owner (maskNative before.1.1).beacons ((maskNative before.1.1, before.1.2), before.2) held original originalSupported

/-- The real typed Bundle byte-result map preserves the same session invariant and full reached state. -/
theorem typed_bundle_atom_session_invariant [AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (owner : Nat)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : AtomSessionInvariant before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.bundle owner)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.bundle owner))).run before)) :
    AtomSessionInvariant result.2.2 := by
  change result ∈ support ((Component.Commands.liftObserved (_ <$> Component.BeaconBundle.bundle cfg.setup cfg.checks
    cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer owner)).run before) at supported
  simp only [Component.Commands.lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact bundle_atom_session_invariant cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge cfg.writer owner before.2 held actual actualSupported
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_bundle_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_bundle_atom_session_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_session_provider_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_bundle_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_atom_session_invariant]
