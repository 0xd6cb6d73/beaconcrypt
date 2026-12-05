-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerRecordDispatch

/-! Actual Accept keeps native owner coordinates while its real provider, journals and server evolve. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A I E : Type} {base : OracleSpec I}

/-- Local native owner frames and full provider lifetimes compose on the same supported adaptive result. -/
theorem service_owner_provider_program {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (ServiceM n source P KemSK))
    (steps : ∀ query before result, result ∈ support ((implementation query).run before) →
      result.2.1.1.beacons = before.1.1.beacons ∧ ProviderExtends before.1.2.1 result.2.1.2.1)
    (work : OracleComp spec A) (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ ProviderExtends before.1.2.1 result.2.1.2.1 :=
  ⟨service_owner_program implementation (fun q s r h => (steps q s r h).1) work before result supported,
    service_provider_lifetime implementation (fun q s r h => (steps q s r h).2) work before result supported⟩

/-- Actual auxiliary authentication/classical work retains owners and the same complete private provider. -/
theorem server_auxiliary_owner_provider_frame (work : StateT RegistrationServerRoleBackend.State ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.auxiliary work).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Component.ServerAccept.auxiliary, Component.finishNative, nativeWork,
    StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact ⟨rfl, rfl⟩

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- The actual Server primitive retains owners and internally supplies the routed provider lifetime. -/
theorem server_kernel_owner_provider_lifetime
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support
      ((Component.ServerAccept.kernel setup checks representation seed selected pairs publicKey challenge exposed query).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ ProviderExtends before.1.2.1 result.2.1.2.1 := by
  rcases query with (query | query) | query
  · have frame := server_auxiliary_owner_provider_frame
      (RegistrationNativeKemBackend.serverOther setup checks representation seed query) before result supported
    exact ⟨frame.1, by rw [frame.2]; exact provider_extends_refl _⟩
  · exact ⟨component_routed_owner_frame setup selected pairs publicKey challenge exposed (.inr query) before result supported,
      component_provider_extends setup selected pairs publicKey challenge exposed (.inr query) before result supported⟩
  · simp only [Component.ServerAccept.kernel, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨rfl, provider_extends_refl _⟩

/-- Actual old Server work journals first and then retains owners/provider through its same full primitive execution. -/
theorem server_old_owner_provider_lifetime
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × State n source P KemSK)
    (supported : result ∈ support
      ((Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed query).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ ProviderExtends before.1.2.1 result.2.1.2.1 := by
  simp only [Component.ServerAccept.old, StateT.run_bind, Component.ServerAccept.journal_run, pure_bind] at supported
  have framed := service_owner_provider_program _
    (server_kernel_owner_provider_lifetime setup checks representation seed selected pairs publicKey challenge exposed)
    _ _ result supported
  exact framed

/-- Local observed-query owner/lifetime facts compose on the same complete adaptive result. -/
theorem observed_owner_provider_program {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec
      (StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec)))
    (steps : ∀ query before result, result ∈ support ((implementation query).run before) →
      result.2.2.1.1.beacons = before.2.1.1.beacons ∧ ProviderExtends before.2.1.2.1 result.2.2.1.2.1)
    (work : OracleComp spec A) (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    result.2.2.1.1.beacons = before.2.1.1.beacons ∧ ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨rfl, provider_extends_refl _⟩
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    have head := steps query before (reply, middle) queried
    have tail := ih reply middle result continued
    exact ⟨tail.1.trans head.1, provider_extends_trans _ _ _ head.2 tail.2⟩

/-- Actual root and ordinary Server driving retain owners and the same reached provider lifetime. -/
theorem server_driver_owner_provider_lifetime (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      ((Component.ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex query).run before)) :
    result.2.2.1.1.beacons = before.2.1.1.beacons ∧ ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  cases query with
  | inl query =>
    change result ∈ support (do
      let entered ← (fun actual : Unit × State n source P KemSK => (actual.1, (before.1, actual.2))) <$>
        (Component.ServerAccept.journal (.root
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1))).run before.2
      (rootProgram setup.hmac rootIndex query).run entered.2) at supported
    simp only [Component.ServerAccept.journal_run, map_pure, pure_bind,
      RegistrationWorldAgreement.recorded, List.append_nil] at supported
    have owners := root_program_owner_frame setup.hmac rootIndex query _ result supported
    have provider := root_program_provider_frame setup.hmac rootIndex query _ result supported
    exact ⟨owners, by rw [provider]; exact provider_extends_refl _⟩
  | inr query =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (Component.ServerAccept.old setup checks representation seed selected pairs publicKey challenge exposed query).run before.2) at supported
    simp only [support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    exact server_old_owner_provider_lifetime setup checks representation seed selected pairs publicKey challenge exposed query before.2 actual actualSupported

section
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- Original authentication keeps all actual hash/verification effects while retaining native owners/provider. -/
theorem server_authentication_owner_provider_frame (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : State n source P KemSK)
    (result : RustM (List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event × registration.InitAuthentication) ×
      State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.authentication crypto verify pin packet).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  apply finish_native_owner_provider_frame _ before _ result supported
  intro actual actualSupported
  exact record_service_owner_provider_program Component.World.queries
    (fun _ entering returned queried => record_world_owner_provider_frame _ entering returned queried)
    _ before actual actualSupported

end

/-- A local actual frontend callback frame lifts through Get, the reached current state and its real commit. -/
theorem frontend_owner_provider_program
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (ServiceM n source P KemSK) A)
    (frames : ∀ frontend before result, result ∈ support ((work.run frontend).run before) →
      result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((frontendWork work).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [frontendWork, StateT.run_bind, get_native_run, put_native_run,
    StateT.run_pure, pure_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at continued
  subst result
  have framed := frames _ _ actual queried
  exact framed

/-- Original replay-aware retention preserves actual lower updates while retaining native owners/provider. -/
theorem server_retain_owner_provider_frame
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : State n source P KemSK) (result : RustM (Option Nat) × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.retain ready).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  apply frontend_owner_provider_program _ _ before result supported
  intro frontend entering returned returnedSupported
  simp only [StateT.run, StateT.lift, mem_support_bind_iff] at returnedSupported
  obtain ⟨actual, _, continued⟩ := returnedSupported
  simp only [support_pure, Set.mem_singleton_iff] at continued
  subst returned
  exact ⟨rfl, rfl⟩

private theorem observedBodyFrame (work : ServiceM n source P KemSK A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (frames : ∀ actual, actual ∈ support (work.run before.2) →
      actual.2.1.1.beacons = before.2.1.1.beacons ∧ actual.2.1.2.1 = before.2.1.2.1)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> work.run before.2)) :
    result.2.2.1.1.beacons = before.2.1.1.beacons ∧ result.2.2.1.2.1 = before.2.1.2.1 := by
  simp only [support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact frames actual actualSupported

section
attribute [local irreducible] Component.ServerAccept.authentication

/-- All actual Accept side operations retain owners/provider while keeping authentication, parsed count and reservation effects. -/
theorem server_side_owner_provider_frame (reserveRegistration : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.ServerAccept.side setup reserveRegistration query).run before)) :
    result.2.2.1.1.beacons = before.2.1.1.beacons ∧ result.2.2.1.2.1 = before.2.1.2.1 := by
  cases query with
  | view =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> (do
      let current ← getNative
      pure (⟨current.server.control, current.server.consumed⟩ :
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.View)).run before.2) at supported
    apply observedBodyFrame _ before _ result supported
    intro actual actualSupported
    simp only [StateT.run_bind, get_native_run, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff] at actualSupported
    subst actual
    exact ⟨rfl, rfl⟩
  | tick =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> (do
      let current ← getNative
      putNative {current with parsedAccepts := current.parsedAccepts + 1}).run before.2) at supported
    apply observedBodyFrame _ before _ result supported
    intro actual actualSupported
    simp only [StateT.run_bind, get_native_run, put_native_run, pure_bind,
      support_pure, Set.mem_singleton_iff] at actualSupported
    subst actual
    exact ⟨rfl, rfl⟩
  | pin =>
    change result ∈ support ((fun actual : RustM (core.option.Option session.ServerAuthenticationPin) × State n source P KemSK => (actual.1, (before.1, actual.2))) <$> (do
      let current ← getNative
      pure (.ok (.Some current.server.pin) : RustM (core.option.Option session.ServerAuthenticationPin))).run before.2) at supported
    apply observedBodyFrame _ before _ result supported
    intro actual actualSupported
    simp only [StateT.run_bind, get_native_run, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff] at actualSupported
    subst actual
    exact ⟨rfl, rfl⟩
  | authenticate pin packet =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (Component.ServerAccept.authentication setup.source.crypto source.verify pin packet).run before.2) at supported
    exact observedBodyFrame _ before
      (server_authentication_owner_provider_frame setup.source.crypto source.verify pin packet before.2) result supported
  | reserve =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (platformWork reserveRegistration).run before.2) at supported
    exact observedBodyFrame _ before (record_platform_owner_provider_frame reserveRegistration before.2) result supported

end

/-- Every actual Current query supplies its own complete owner/provider lifetime internally. -/
theorem server_accept_handler_owner_lifetime (reserveRegistration : StateT P ProbComp Bool) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.ServerAccept.acceptHandler setup checks representation seed selected
      pairs publicKey challenge exposed reserveRegistration rootIndex query).run before)) :
    result.2.2.1.1.beacons = before.2.1.1.beacons ∧ ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  rcases query with ((query | ready) | query)
  · exact server_driver_owner_provider_lifetime setup checks representation seed selected pairs publicKey challenge exposed
      rootIndex query before result supported
  · change result ∈ support ((fun actual : RustM (Option Nat) × State n source P KemSK =>
      (actual.1, (before.1, actual.2))) <$> (Component.ServerAccept.retain ready).run before.2) at supported
    have frame := observedBodyFrame _ before (server_retain_owner_provider_frame ready before.2) result supported
    exact ⟨frame.1, by rw [frame.2]; exact provider_extends_refl _⟩
  · have frame := server_side_owner_provider_frame setup reserveRegistration query before result supported
    exact ⟨frame.1, by rw [frame.2]; exact provider_extends_refl _⟩

section
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

/-- The literal typed Accept runs once with all actual branches and retains the same complete reached owner/provider lifetime. -/
theorem server_accept_observed_owner_lifetime (reserveRegistration : StateT P ProbComp Bool) (rootIndex : Nat)
    (packet : registration.InitPacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RustM (Option Nat) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.ServerAccept.observed setup checks representation seed selected
      pairs publicKey challenge exposed reserveRegistration rootIndex packet).run before)) :
    result.2.2.1.1.beacons = before.2.1.1.beacons ∧ ProviderExtends before.2.1.2.1 result.2.2.1.2.1 :=
  observed_owner_provider_program _
    (server_accept_handler_owner_lifetime setup checks representation seed selected pairs publicKey challenge exposed
      reserveRegistration rootIndex) _ before result supported

/-- Actual typed Accept transports its internal owner range through the same observed execution and reached pool. -/
theorem typed_accept_owner_handles [AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (packet : registration.InitPacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : OwnerHandles before.2.1.1.beacons before.2.1.2.1.1.keys.length)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.accept packet)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.accept packet))).run before)) :
    OwnerHandles result.2.2.1.1.beacons result.2.2.1.2.1.1.keys.length := by
  have frame := server_accept_observed_owner_lifetime cfg.setup cfg.checks cfg.representation cfg.created.seed
    cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration rootIndex packet before result supported
  exact owner_handles_transport before.2 result.2.2 held
    (congrArg (fun owners => owners.map RegistrationNativeBeaconFrontend.Owner.kemHandle) frame.1) frame.2

end

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_owner_provider_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_owner_provider_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_auxiliary_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_auxiliary_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_kernel_owner_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_kernel_owner_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_old_owner_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_old_owner_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_owner_provider_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_owner_provider_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_driver_owner_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_driver_owner_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_authentication_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_authentication_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.frontend_owner_provider_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.frontend_owner_provider_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_side_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_side_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_handler_owner_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_handler_owner_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_owner_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_owner_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_accept_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_accept_owner_handles

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_owner_provider_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_owner_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_provider_lifetime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_kernel_owner_provider_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_auxiliary_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_extends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_old_owner_provider_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_kernel_owner_provider_lifetime,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_owner_provider_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_driver_owner_provider_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_owner_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_old_owner_provider_lifetime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_authentication_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_native_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_service_owner_provider_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.frontend_owner_provider_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.get_native_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.frontend_owner_provider_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_side_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_authentication_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_platform_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_handler_owner_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_driver_owner_provider_lifetime,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_side_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_owner_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_owner_provider_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_handler_owner_lifetime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_accept_owner_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_owner_lifetime,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_transport]
