-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBundle

/-! The actual new-root leaf changes roots, receipts and observations while retaining the installed Server peer table. The original Server primitive interpreter and journal also preserve that table, so its complete actual driver supplies every reached floor internally without an old-query restriction or source certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

/-- The actual new-root leaf retains the installed Server table through every original request/word/cache branch. -/
theorem root_leaf (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle × State n source P KemSK)
    (reached : result ∈ support ((rootLeaf hmac index request word).run before)) : ServerFloorH result.2.1.1 := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · cases word with
    | literal value =>
        simp only [rootLeaf, StateT.run, ite_eq_left admitted, pure_bind, support_pure, Set.mem_singleton_iff] at reached
        subst result
        exact held
    | atom =>
        simp only [rootLeaf, StateT.run, ite_eq_left admitted, mem_support_bind_iff] at reached
        obtain ⟨selected, _called, returned⟩ := reached
        simp only [support_pure, Set.mem_singleton_iff] at returned
        subst result
        cases selected.1 <;> exact held
  · simp only [rootLeaf, StateT.run, ite_eq_right admitted, pure_bind, support_pure, Set.mem_singleton_iff] at reached
    subst result
    exact held

/-- The actual new-root observation extension preserves the floor of its same complete reached State. -/
theorem root_program (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (held : ServerFloorH before.2.1.1)
    (result : Bool × (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((rootProgram hmac index query).run before)) : ServerFloorH result.2.2.1.1 := by
  simp only [rootProgram, StateT.run, mem_support_bind_iff] at reached
  obtain ⟨selected, called, returned⟩ := reached
  have actual := root_leaf hmac index _ _ before.2 held selected called
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact actual

private theorem interpret_floor {J : Type} {spec : OracleSpec J} (work : OracleComp spec A)
    (impl : QueryImpl spec (ServiceM n source P KemSK))
    (body : ∀ query before, ServerFloorH before.1.1 →
      ∀ result ∈ support ((impl query).run before), ServerFloorH result.2.1.1)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((simulateQ impl work).run before)) : ServerFloorH result.2.1.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact ih middle.1 middle.2 (body query before held middle called) result continued

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

private theorem kernel_floor (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.ServerAccept.kernel setup checks representation seed selected pairs
      publicKey challenge exposed query).run before)) : ServerFloorH result.2.1.1 := by
  rcases query with (query | query) | query
  · exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.primitive setup checks representation seed query before held result reached
  · exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.routed_kem setup selected pairs publicKey challenge exposed (.inr query) before held result reached
  · change result ∈ support (pure (.None, before) : OracleComp ServiceSpec _) at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    subst result
    exact held

private theorem old_floor (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.ServerAccept.old setup checks representation seed selected pairs
      publicKey challenge exposed query).run before)) : ServerFloorH result.2.1.1 := by
  simp only [Component.ServerAccept.old, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨journaled, called, continued⟩ := reached
  have actual := RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.journal query.1 before held journaled called
  exact interpret_floor _ _ (kernel_floor setup checks representation seed selected pairs publicKey challenge exposed)
    journaled.2 actual result continued

private theorem observe_floor (work : ServiceM n source P KemSK A)
    (body : ∀ before, ServerFloorH before.1.1 →
      ∀ result ∈ support (work.run before), ServerFloorH result.2.1.1)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (held : ServerFloorH before.2.1.1)
    (result : A × (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> work.run before.2)) :
    ServerFloorH result.2.2.1.1 := by
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact body before.2 held actual called

/-- Every literal Server driver query preserves its actual complete observed State floor internally. -/
theorem server_driver (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (held : ServerFloorH before.2.1.1)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.ServerAccept.driver setup checks representation seed selected pairs
      publicKey challenge exposed rootIndex query).run before)) : ServerFloorH result.2.2.1.1 := by
  rcases query with query | query
  · simp only [Component.ServerAccept.driver, StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨journaled, called, continued⟩ := reached
    have actual := observe_floor _
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.journal (.root
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1))) before held journaled called
    exact root_program setup.hmac rootIndex query journaled.2 actual result continued
  · exact observe_floor _ (old_floor setup checks representation seed selected pairs publicKey challenge exposed query)
      before held result reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.root_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.root_leaf

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.root_leaf includes [
  mem_support_bind_iff]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.root_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.root_program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.root_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.root_leaf]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.server_driver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.server_driver

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.server_driver includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.root_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.journal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.primitive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.routed_kem]
