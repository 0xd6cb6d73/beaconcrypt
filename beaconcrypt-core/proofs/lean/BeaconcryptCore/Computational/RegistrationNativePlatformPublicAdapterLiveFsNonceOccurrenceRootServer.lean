-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceRootBundle

/-! The actual server callbacks and original bounded agreement entry preserve the internal native-root and memo invariant. Root queries use the SAME selected memo index; ordinary queries retain their journal, KEM and role-backend effects. Full observations and reached states remain in the same result. Authentication, retention and the outer Accept wrapper are composed separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A I : Type} {base : OracleSpec I}

/-- Original auxiliary role work changes its actual role state while preserving synthetic root fields. -/
theorem server_auxiliary_root_state_invariant (index : Nat)
    (work : StateT RegistrationServerRoleBackend.State ProbComp A)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.auxiliary work).run before)) :
    RootStateInvariant index result.2 := by
  simp only [Component.ServerAccept.auxiliary, Component.finishNative, nativeWork,
    StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact held

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- Every actual ordinary server primitive supplies its own same-result root-state transport. -/
theorem server_kernel_root_state_invariant (index : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support
      ((Component.ServerAccept.kernel setup checks representation seed selected pairs publicKey challenge exposed query).run before)) :
    RootStateInvariant index result.2 := by
  rcases query with (query | query) | query
  · exact server_auxiliary_root_state_invariant index
      (RegistrationNativeKemBackend.serverOther setup checks representation seed query) before held result supported
  · exact routed_root_state_invariant setup index selected pairs publicKey challenge exposed
      (.inr query) before held result supported
  · simp only [Component.ServerAccept.kernel, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held

/-- The original journal precedes the SAME actual ordinary server program and preserves the root fields. -/
theorem server_old_root_state_invariant (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × State n source P KemSK)
    (supported : result ∈ support
      ((Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed query).run before)) :
    RootStateInvariant index result.2 := by
  simp only [Component.ServerAccept.old, StateT.run_bind, Component.ServerAccept.journal_run, pure_bind] at supported
  refine service_root_state_invariant _ index
    (server_kernel_root_state_invariant setup checks representation seed selected pairs publicKey challenge exposed index)
    _ _ ?_ result supported
  exact held

/-- Actual observed callback preservation composes through full adaptive work, keeping each reached observation/Word pair. -/
theorem observed_root_state_program {ι : Type} {spec : OracleSpec ι} (index : Nat)
    (implementation : QueryImpl spec
      (StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec)))
    (steps : ∀ query before, RootStateInvariant index before.2 → ∀ result,
      result ∈ support ((implementation query).run before) → RootStateInvariant index result.2.2)
    (work : OracleComp spec A) (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant index before.2)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    RootStateInvariant index result.2.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact ih reply middle (steps query before held (reply, middle) queried) result continued

/-- The actual root/ordinary server driver internally supplies every root-state callback at the SAME root index. -/
theorem server_driver_root_state_invariant (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant rootIndex before.2)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      ((Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex query).run before)) :
    RootStateInvariant rootIndex result.2.2 := by
  cases query with
  | inl query =>
    change result ∈ support (do
      let entered ← (fun actual : Unit × State n source P KemSK => (actual.1, (before.1, actual.2))) <$>
        (Component.ServerAccept.journal (.root
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1))).run before.2
      (rootProgram setup.hmac rootIndex query).run entered.2) at supported
    simp only [Component.ServerAccept.journal_run, map_pure, pure_bind,
      RegistrationWorldAgreement.recorded, List.append_nil] at supported
    refine root_program_state_invariant setup.hmac rootIndex query _ ?_ result supported
    exact held
  | inr query =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed query).run before.2) at supported
    simp only [support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    exact server_old_root_state_invariant setup checks representation seed selected pairs publicKey challenge exposed
      rootIndex query before.2 held actual actualSupported

/-- The exact original server entry retains root state with every actual failure/completion and full reached result. -/
theorem server_entry_root_state_invariant (rootIndex : Nat)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant rootIndex before.2)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ
      (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before)) :
    RootStateInvariant rootIndex result.2.2 :=
  observed_root_state_program rootIndex _
    (server_driver_root_state_invariant setup checks representation seed selected pairs publicKey challenge exposed rootIndex)
    _ before held result supported
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_auxiliary_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_auxiliary_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_kernel_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_kernel_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_old_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_old_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_root_state_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_root_state_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_driver_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_driver_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_root_state_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_auxiliary_root_state_invariant includes [support_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_root_state_program includes [OracleComp.inductionOn]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_kernel_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_auxiliary_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_old_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_kernel_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_driver_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_old_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_root_state_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_driver_root_state_invariant]
