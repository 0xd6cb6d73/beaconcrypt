-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceRootCreate

/-! The original Bundle program preserves the internal root-table and memo invariant. Its actual syntax supplies the allowed callback family internally; masked World work and the real writer retain the root fields. Full owner/result/current-state rejoin and typed byte maps remain unchanged. -/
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

private theorem allowed_root_state_program {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (ServiceM n source P KemSK)) (allowed : spec.Domain → Prop)
    (steps : ∀ query, allowed query → ∀ index before,
      RootStateInvariant index before → ∀ result, result ∈ support ((implementation query).run before) →
        RootStateInvariant index result.2)
    (work : OracleComp spec A) (queries : AllQueriesSatisfy work allowed)
    (index : Nat) (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    RootStateInvariant index result.2 := by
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
      (steps query allowedHead.1 index before held (reply, middle) queried) result continued

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Actual Bundle callbacks preserve root state on the allowed family supplied by its original program syntax. -/
theorem bundle_handler_root_state_invariant (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed query)
    (index : Nat) (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer query).run before)) :
    RootStateInvariant index result.2 := by
  rcases query with (query | query) | query
  · exact world_query_root_state_invariant index query before held result supported
  · cases allowed
  · exact platform_root_state_invariant index _ before held result supported

/-- The exact original Bundle program internally supplies every allowed query obligation, for arbitrary actual owners. -/
theorem bundle_program_root_state_invariant (index owner : Nat)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK)
    (held : RootStateInvariant index before)
    (result : (RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.BeaconBundle.handler setup checks representation created selected pairs publicKey challenge writer)
      ((Component.BeaconBundle.program setup owner).run owners)).run before)) :
    RootStateInvariant index result.2 :=
  allowed_root_state_program _ RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed
    (bundle_handler_root_state_invariant setup checks representation created selected pairs publicKey challenge writer)
    _ (Component.BeaconBundle.program_queries setup owner owners) index before held result supported

/-- Actual Bundle rejoins returned owners and World into the SAME reached native roots and memo. -/
theorem bundle_root_state_invariant (index owner : Nat) (before : State n source P KemSK)
    (held : RootStateInvariant index before)
    (result : RustM (Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge writer owner).run before)) :
    RootStateInvariant index result.2 := by
  simp only [Component.BeaconBundle.bundle, StateT.run_bind, StateT.run_map, get_native_run,
    put_native_run, pure_bind, map_pure, bind_pure_comp, support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  exact bundle_program_root_state_invariant setup checks representation created selected pairs publicKey challenge writer
    index owner (maskNative before.1.1).beacons ((maskNative before.1.1, before.1.2), before.2) held original originalSupported

/-- The real typed Bundle byte-result map preserves the same root invariant and full reached state. -/
theorem typed_bundle_root_state_invariant [AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (index owner : Nat)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant index before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.bundle owner)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.bundle owner))).run before)) :
    RootStateInvariant index result.2.2 := by
  change result ∈ support ((Component.Commands.liftObserved (_ <$> Component.BeaconBundle.bundle cfg.setup cfg.checks
    cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer owner)).run before) at supported
  simp only [Component.Commands.lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact bundle_root_state_invariant cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge cfg.writer index owner before.2 held actual actualSupported
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_bundle_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_bundle_root_state_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handler_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_program_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_bundle_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_root_state_invariant]
