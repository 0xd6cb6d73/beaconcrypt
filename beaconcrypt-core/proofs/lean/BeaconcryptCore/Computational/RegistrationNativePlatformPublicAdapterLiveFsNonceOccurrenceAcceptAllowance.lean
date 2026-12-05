-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceBundleAllowance

/-! Actual Accept keeps its original authentication, root driving, replay retention and full reached state while preserving physical sender allowance. The ordinary callback obligations are proved internally, then combined with the nonreplenishable server and Beacon credits on the same typed result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A J : Type} {base : OracleSpec I} {spec : OracleSpec J}
variable (direction : Direction) (ordinal : Nat)

private theorem accept_tables_allowance (before after : State n source P KemSK)
    (framed : physicalTables after = physicalTables before) :
    recordAllowance direction ordinal after.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world :=
  (record_allowance_frame direction ordinal _ _ (congrArg Prod.fst framed) (congrArg Prod.snd framed)).le

private theorem accept_service_allowance
    (implementation : QueryImpl spec (ServiceM n source P KemSK))
    (steps : ∀ query before result, result ∈ support ((implementation query).run before) →
      recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world)
    (work : OracleComp spec A) (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_refl _
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact (ih reply middle result continued).trans (steps query before (reply, middle) queried)

private theorem accept_observed_program_allowance
    (implementation : QueryImpl spec (StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec)))
    (steps : ∀ query before result, result ∈ support ((implementation query).run before) →
      recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.2.1.1.server.world.world)
    (work : OracleComp spec A) (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.2.1.1.server.world.world := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_refl _
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact (ih reply middle result continued).trans (steps query before (reply, middle) queried)

private theorem accept_finish_native_allowance (work : ServiceM n source P KemSK A)
    (before : State n source P KemSK)
    (steps : ∀ actual, actual ∈ support (work.run before) →
      recordAllowance direction ordinal actual.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((Component.finishNative work).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  change result ∈ support ((fun actual => (actual.1, ((maskNative actual.2.1.1, actual.2.1.2), actual.2.2))) <$> work.run before) at supported
  rw [support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  exact steps actual entered

/-- Actual auxiliary server work retains physical allowance while keeping its actual backend result and reached state. -/
theorem accept_auxiliary_allowance (work : StateT RegistrationServerRoleBackend.State ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.auxiliary work).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  simp only [Component.ServerAccept.auxiliary, Component.finishNative, nativeWork, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact Nat.le_refl _

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- The actual Server ordinary primitive supplies its own physical allowance frame, including routed KEM and absence. -/
theorem accept_kernel_allowance (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.kernel setup checks representation seed selected pairs publicKey challenge exposed query).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  rcases query with (query | query) | query
  · exact accept_auxiliary_allowance direction ordinal _ before result supported
  · exact accept_tables_allowance direction ordinal before result.2
      (finish_routed_physical_frame setup selected pairs publicKey challenge exposed (.inr query) before result supported)
  · simp only [Component.ServerAccept.kernel, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_refl _

private theorem accept_old_allowance (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed query).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  simp only [Component.ServerAccept.old, StateT.run_bind, Component.ServerAccept.journal_run, pure_bind] at supported
  have paid := accept_service_allowance direction ordinal _
    (accept_kernel_allowance direction ordinal setup checks representation seed selected pairs publicKey challenge exposed) _ _ result supported
  exact paid

/-- Actual root driving keeps both physical tables while retaining its real memo, roots, journal and observations. -/
theorem accept_driver_allowance (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex query).run before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.2.1.1.server.world.world := by
  cases query with
  | inl query =>
    change result ∈ support (do
      let entered ← (fun actual : Unit × State n source P KemSK => (actual.1, (before.1, actual.2))) <$>
        (Component.ServerAccept.journal (.root (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1))).run before.2
      (rootProgram setup.hmac rootIndex query).run entered.2) at supported
    simp only [Component.ServerAccept.journal_run, map_pure, pure_bind, RegistrationWorldAgreement.recorded, List.append_nil] at supported
    simp only [rootProgram, StateT.run, mem_support_bind_iff] at supported
    obtain ⟨leaf, entered, final⟩ := supported
    simp only [support_pure, Set.mem_singleton_iff] at final
    subst result
    have framed := finish_root_leaf_physical_frame setup.hmac rootIndex _ query.2 _ leaf entered
    have paid := accept_tables_allowance direction ordinal _ _ framed
    exact paid
  | inr query =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed query).run before.2) at supported
    rw [support_map] at supported
    obtain ⟨actual, entered, rfl⟩ := supported
    exact accept_old_allowance direction ordinal setup checks representation seed selected pairs publicKey challenge exposed query before.2 actual entered


private theorem accept_authentication_call_allowance (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) (before : State n source P KemSK)
    (result : RegistrationAuthenticationExecutor.Spec.Range query × State n source P KemSK)
    (supported : result ∈ support (((Component.World.queries ∘ₛ Component.ServerAccept.authenticationCalls crypto verify) query).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  cases query with
  | hash request =>
    change result ∈ support (((fun digest => core.option.Option.Some (RegistrationAuthenticationShared.digestArray digest)) <$>
      Component.World.queries (.inr (.hash (RegistrationInputs.hashBytes request)))).run before) at supported
    rw [StateT.run_map, support_map] at supported
    obtain ⟨actual, entered, rfl⟩ := supported
    exact world_work_allowance direction ordinal (effects (.inr (.hash (RegistrationInputs.hashBytes request)))) before
      (fun raw queried => administrative_effect_allowance direction ordinal (.inr (.hash (RegistrationInputs.hashBytes request))) rfl _ raw queried)
      actual entered
  | mldsa request =>
    simp only [QueryImpl.apply_compose, Component.ServerAccept.authenticationCalls, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_refl _
  | ed25519 request =>
    simp only [QueryImpl.apply_compose, Component.ServerAccept.authenticationCalls, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_refl _

section
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- Actual pin-bound authentication supplies its original hash/verification allowance internally on every Rust outcome. -/
theorem accept_authentication_allowance (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : State n source P KemSK)
    (result : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.authentication crypto verify pin packet).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  apply accept_finish_native_allowance direction ordinal _ before _ result supported
  intro actual entered
  rw [← QueryImpl.simulateQ_compose] at entered
  exact accept_service_allowance direction ordinal _ (accept_authentication_call_allowance direction ordinal crypto verify)
    _ before actual entered

end

private theorem accept_frontend_allowance
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State (ServiceM n source P KemSK) A)
    (steps : ∀ frontend before result, result ∈ support ((work.run frontend).run before) →
      recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((frontendWork work).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  simp only [frontendWork, StateT.run_bind, get_native_run, put_native_run, StateT.run_pure, pure_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at continued
  subst result
  have paid := steps _ _ actual queried
  exact paid

/-- Actual replay-aware retention changes its real frontend fields while retaining physical sender allowance. -/
theorem accept_retain_allowance (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : State n source P KemSK) (result : RustM (Option Nat) × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.retain ready).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  apply accept_frontend_allowance direction ordinal _ _ before result supported
  intro frontend entering returned returnedSupported
  simp only [StateT.run, StateT.lift, mem_support_bind_iff] at returnedSupported
  obtain ⟨actual, _, continued⟩ := returnedSupported
  simp only [support_pure, Set.mem_singleton_iff] at continued
  subst returned
  exact Nat.le_refl _

private theorem accept_observed_body_allowance (work : ServiceM n source P KemSK A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (steps : ∀ actual, actual ∈ support (work.run before.2) →
      recordAllowance direction ordinal actual.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.2.1.1.server.world.world)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> work.run before.2)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.2.1.1.server.world.world := by
  rw [support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  exact steps actual entered

section
attribute [local irreducible] Component.ServerAccept.authentication

private theorem accept_side_allowance (reserveRegistration : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.ServerAccept.side setup reserveRegistration query).run before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.2.1.1.server.world.world := by
  cases query with
  | view =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> (do
      let current ← getNative
      pure (⟨current.server.control, current.server.consumed⟩ :
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.View)).run before.2) at supported
    apply accept_observed_body_allowance direction ordinal _ before _ result supported
    intro actual actualSupported
    simp only [StateT.run_bind, get_native_run, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff] at actualSupported
    subst actual
    exact Nat.le_refl _
  | tick =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> (do
      let current ← getNative
      putNative {current with parsedAccepts := current.parsedAccepts + 1}).run before.2) at supported
    apply accept_observed_body_allowance direction ordinal _ before _ result supported
    intro actual actualSupported
    simp only [StateT.run_bind, get_native_run, put_native_run, pure_bind,
      support_pure, Set.mem_singleton_iff] at actualSupported
    subst actual
    exact Nat.le_refl _
  | pin =>
    change result ∈ support ((fun actual : RustM (core.option.Option session.ServerAuthenticationPin) × State n source P KemSK =>
      (actual.1, (before.1, actual.2))) <$> (do
      let current ← getNative
      pure (.ok (.Some current.server.pin) : RustM (core.option.Option session.ServerAuthenticationPin))).run before.2) at supported
    apply accept_observed_body_allowance direction ordinal _ before _ result supported
    intro actual actualSupported
    simp only [StateT.run_bind, get_native_run, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff] at actualSupported
    subst actual
    exact Nat.le_refl _
  | authenticate pin packet =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (Component.ServerAccept.authentication setup.source.crypto source.verify pin packet).run before.2) at supported
    exact accept_observed_body_allowance direction ordinal _ before
      (accept_authentication_allowance direction ordinal setup.source.crypto source.verify pin packet before.2) result supported
  | reserve =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (platformWork reserveRegistration).run before.2) at supported
    exact accept_observed_body_allowance direction ordinal _ before
      (platform_work_allowance direction ordinal reserveRegistration before.2) result supported


end

private theorem accept_handler_allowance (reserveRegistration : StateT P ProbComp Bool) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.ServerAccept.acceptHandler setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex query).run before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.2.1.1.server.world.world := by
  rcases query with ((query | ready) | query)
  · exact accept_driver_allowance direction ordinal setup checks representation seed selected pairs publicKey challenge exposed rootIndex query before result supported
  · change result ∈ support ((fun actual : RustM (Option Nat) × State n source P KemSK =>
      (actual.1, (before.1, actual.2))) <$> (Component.ServerAccept.retain ready).run before.2) at supported
    exact accept_observed_body_allowance direction ordinal _ before
      (accept_retain_allowance direction ordinal ready before.2) result supported
  · exact accept_side_allowance direction ordinal setup reserveRegistration query before result supported

section
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

/-- Complete actual observed Accept pays its physical allowance on the SAME full result and arbitrary entering observations. -/
theorem accept_observed_allowance (reserveRegistration : StateT P ProbComp Bool) (rootIndex : Nat)
    (packet : registration.InitPacket) (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RustM (Option Nat) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.ServerAccept.observed setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex packet).run before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.2.1.1.server.world.world :=
  accept_observed_program_allowance direction ordinal _
    (accept_handler_allowance direction ordinal setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex)
    _ before result supported

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (world : CellService.World) (stop : Direction → Nat)

/-- Actual compiled typed Accept has zero selected sealing queries, retaining authentication and all reached effects. -/
theorem compiled_typed_accept_selected_seal_zero (packet : registration.InitPacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.accept packet))).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  apply compiled_service_selected_class_bound
  exact RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_observed_class cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected
    cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration .seal rootIndex packet before

/-- The SAME actual compiled typed Accept cannot replenish shared physical/lifetime allowance, without a caller invariant. -/
theorem compiled_typed_accept_lifetime_payment (packet : registration.InitPacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.accept packet)) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.accept packet))).run before))).run counter)) :
    lifetimeAllowance direction ordinal cfg.selected result.1.2.2 ≤ lifetimeAllowance direction ordinal cfg.selected before.2 := by
  have actual := compiled_service_forward_support cfg.setup.source world stop direction ordinal _ counter result supported
  have paid := accept_observed_allowance direction ordinal cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge exposed cfg.reserveRegistration rootIndex packet before result.1 actual
  have server := typed_query_server_remaining cfg rootIndex exposed direction (.inr (.accept packet)) before result.1 actual
  have beacon := typed_query_beacon_remaining cfg rootIndex exposed direction (.inr (.accept packet)) before result.1 actual
  unfold lifetimeAllowance
  omega

end

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_auxiliary_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_auxiliary_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_auxiliary_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeWork]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_kernel_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_kernel_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_kernel_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_routed_physical_frame]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_driver_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_driver_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_driver_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_root_leaf_physical_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_kernel_allowance]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_authentication_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_authentication_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_authentication_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.administrative_effect_allowance]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_retain_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_retain_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_retain_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontendWork]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_observed_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_observed_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_observed_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_driver_allowance, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_authentication_allowance, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_retain_allowance]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_accept_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_accept_selected_seal_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_accept_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_selected_class_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_observed_class]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_accept_lifetime_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_accept_lifetime_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_accept_lifetime_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.accept_observed_allowance, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_server_remaining, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_beacon_remaining]
