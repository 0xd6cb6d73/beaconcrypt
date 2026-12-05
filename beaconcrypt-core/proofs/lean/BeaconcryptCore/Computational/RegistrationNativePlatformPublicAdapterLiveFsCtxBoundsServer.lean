-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsBundleProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentServerAccept
import BeaconcryptCore.Computational.RegistrationAuthenticationHashBounds

/-! Actual Server agreement, provider, root and replay-store callbacks retain their complete state at zero CTX class cost. Mandatory authentication contributes its one literal hash. All callback bounds are supplied internally from the original programs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

/-- Journaling keeps the original actual request and current masks at zero CTX cost. -/
theorem server_journal_class (kind : QueryClass) (request : RegistrationAgreementExecutor.Request)
    (before : State n source P KemSK) :
    ((Component.ServerAccept.journal request).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  rw [Component.ServerAccept.journal_run]
  exact isQueryBoundP_pure _ _ _

section Configured
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- Every actual Server primitive preserves the original classical/provider/full Word transitions without a CTX request. -/
theorem server_kernel_class (kind : QueryClass)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK) :
    ((Component.ServerAccept.kernel setup checks representation seed selected pairs publicKey challenge exposed query).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  rcases query with (query | query) | request
  · exact classical_primitive_class kind setup checks representation seed query before
  · exact routed_kem_class kind setup selected pairs publicKey challenge exposed (.inr query) before
  · exact isQueryBoundP_pure _ _ _

/-- Arbitrary adaptive primitive work has no CTX cost; its complete result and reached Word remain together. -/
theorem server_kernel_program_class (kind : QueryClass)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) A)
    (before : State n source P KemSK) :
    ((simulateQ (Component.ServerAccept.kernel setup checks representation seed selected pairs publicKey challenge exposed) work).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  exact state_class_bound (fun _ => False) (servicePredicate kind) _ work 0 0 (isQueryBoundP_false work 0)
    (fun query current => by
      simpa only [ite_false] using (server_kernel_class setup checks representation seed selected pairs publicKey challenge exposed kind query current)) before

/-- Ordinary Server work journals before executing the original primitive AST, retaining both effects and zero CTX cost. -/
theorem server_old_class (kind : QueryClass)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain) (before : State n source P KemSK) :
    ((Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed query).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  unfold Component.ServerAccept.old
  simp only [StateT.run_bind]
  refine isQueryBoundP_bind (n := 0) (m := 0) (server_journal_class kind query.1 before) ?_
  intro actual _supported
  exact server_kernel_program_class setup checks representation seed selected pairs publicKey challenge exposed kind _ actual.2

/-- Both root and ordinary observed driver paths preserve the complete observation/Word tuple at zero CTX cost. -/
theorem server_driver_class (kind : QueryClass) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed index query).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  cases query with
  | inl query =>
    change (do
      let actual ← (fun result : Unit × State n source P KemSK => (result.1, (before.1, result.2))) <$> (Component.ServerAccept.journal
        (.root (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1))).run before.2
      (rootProgram setup.hmac index query).run actual.2).IsQueryBoundP (servicePredicate kind) 0
    refine isQueryBoundP_bind (n := 0) (m := 0) ?_ ?_
    · simpa only [isQueryBoundP_map_iff] using server_journal_class kind _ before.2
    · intro actual _supported
      exact root_query_class kind setup.hmac index query actual.2
  | inr query =>
    change ((fun result => (result.1, (before.1, result.2))) <$>
      (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed query).run before.2).IsQueryBoundP
        (servicePredicate kind) 0
    simpa only [isQueryBoundP_map_iff] using
      server_old_class setup checks representation seed selected pairs publicKey challenge exposed kind query before.2

/-- Arbitrary adaptive driver work retains every ordered observation and full Word with no source cap or invariant. -/
theorem server_driver_program_class (kind : QueryClass) (index : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((simulateQ (Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed index) work).run before).IsQueryBoundP
      (servicePredicate kind) 0 :=
  state_class_bound (fun _ => False) (servicePredicate kind) _ work 0 0 (isQueryBoundP_false work 0)
    (fun query current => by
      simpa only [ite_false] using (server_driver_class setup checks representation seed selected pairs publicKey challenge exposed kind index query current)) before
end Configured

/-- Actual one-use replay retention keeps its original frontend transition and reached World at zero CTX cost. -/
theorem server_retain_class (kind : QueryClass)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (before : State n source P KemSK) :
    ((Component.ServerAccept.retain ready).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  change ((frontendWork (fun current => StateT.lift (simulateQ ctxQueries (simulateQ Known.coin
    ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run current))))).run before).IsQueryBoundP
      (servicePredicate kind) 0
  rw [frontend_work_run]
  refine isQueryBoundP_bind (n := 0) (m := 0) ?_ (fun _ _ => isQueryBoundP_pure _ _ _)
  simpa only [StateT.run, StateT.lift, bind_pure_comp, isQueryBoundP_map_iff] using coins_service_bound kind _

attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- Actual authentication callbacks expose only the original single hash position; verifications remain pure. -/
theorem server_authentication_source_class (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    (simulateQ (Component.ServerAccept.authenticationCalls (n := n) crypto verify)
      (RegistrationAuthenticationExecutor.begin pin packet)).IsQueryBoundP worldHash 1 := by
  generalize actual : RegistrationAuthenticationExecutor.begin pin packet = work
  apply RawCtxSourceOpen.simulate_bound _ RegistrationAuthenticationHashBounds.IsHash (worldHash (n := n)) work 1
  · rw [← actual]
    exact RegistrationAuthenticationHashBounds.begin_bound pin packet
  intro query
  cases query <;> simp [Component.ServerAccept.authenticationCalls, RegistrationAuthenticationHashBounds.IsHash,
    bind_pure_comp, isQueryBoundP_map_iff, isQueryBoundP_query_iff, worldHash]

/-- Complete actual authentication retains all original events, outcomes and the final current mask, at one hash and no seal/raw opening. -/
theorem server_authentication_class (kind : QueryClass) (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) (before : State n source P KemSK) :
    ((Component.ServerAccept.authentication crypto verify pin packet).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 1 | _ => 0) := by
  unfold Component.ServerAccept.authentication
  apply finish_native_class_bound
  convert state_class_bound (worldHash (n := n)) (servicePredicate kind) (Component.World.queries (n := n) (source := source) (P := P) (KemSK := KemSK)) _ 1
    (match kind with | .hash => 1 | _ => 0) (server_authentication_source_class (n := n) crypto verify pin packet)
    (fun query current => by
      simp only [Component.World.queries, world_work_run, isQueryBoundP_map_iff]
      convert effects_class_bound kind query current.1.1.server.world.world using 1) before using 1
  cases kind <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_journal_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_journal_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_kernel_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_kernel_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_kernel_program_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_kernel_program_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_old_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_old_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_driver_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_driver_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_driver_program_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_driver_program_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_retain_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_retain_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_authentication_source_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_authentication_source_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_authentication_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_authentication_class

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_kernel_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.classical_primitive_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.routed_kem_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_driver_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.root_query_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_old_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_authentication_source_class includes [
  BeaconcryptCore.Computational.RegistrationAuthenticationHashBounds.begin_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_authentication_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.server_authentication_source_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.effects_class_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_native_class_bound]
