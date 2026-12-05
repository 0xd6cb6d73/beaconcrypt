-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin

/-! Concrete agreement primitives and root callbacks retain the public route list and all installed kernels. Their actual full programs compose on the same reached Native. Root handles and observations may grow; no source restoration or immutable-root-map assumption is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation (ExistingKernels)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects (SameKernels)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

/-- Actual callbacks retain public frontend routes while transporting every previously live kernel. -/
def Retains (after before : Native n source P) : Prop :=
  after.beacons = before.beacons ∧ ExistingKernels after before

/-- Literal native identity retains every route and directional kernel property. -/
theorem retains_refl (before : Native n source P) : Retains before before :=
  ⟨rfl, fun _ current present => ⟨current, present, fun _ held => held⟩⟩

/-- Actual callback composition uses the same intermediate native state. -/
theorem retains_trans (last middle first : Native n source P)
    (later : Retains last middle) (earlier : Retains middle first) : Retains last first :=
  ⟨later.1.trans earlier.1,
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.existing_trans _ _ _ later.2 earlier.2⟩

/-- Complete native table preservation supplies old-kernel transport and unchanged frontend routes. -/
theorem retains_same (after before : Native n source P) (same : SameKernels after before) : Retains after before :=
  ⟨same.2.2.2.2, RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.existing_same _ _ same⟩

/-- Every actual World effect keeps the public frontend route list, including lifecycle and installation callbacks. -/
theorem world_beacons (query : (EnvEffects n).Domain) (before : State n source P KemSK)
    (result : (EnvEffects n).Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries query).run before)) :
    result.2.1.1.beacons = before.1.1.beacons := by
  dsimp only [Component.World.maskedQueries, Component.finishNative, StateT.run] at reached
  rw [support_map] at reached
  obtain ⟨masked, called, rfl⟩ := reached
  change masked ∈ support ((worldWork (effects query)).run before) at called
  rw [world_work_run, support_map] at called
  obtain ⟨actual, _, rfl⟩ := called
  rfl

/-- The actual uniform callback retains routes and all installed kernels. -/
theorem uniform (coin : unifSpec.Domain) (before : State n source P KemSK)
    (result : unifSpec.Range coin × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inl coin)).run before)) :
    Retains result.2.1.1 before.1.1 :=
  ⟨world_beacons (.inl coin) before result reached,
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.stable_existing _ _
      (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.uniform coin before result reached)⟩

/-- Every actual owner advance retains public routes and every established kernel, even when it rejects. -/
theorem advance_owner (owner : Nat) (phase : InactivePhase) (before : State n source P KemSK)
    (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inr (.advanceOwner owner phase))).run before)) :
    Retains result.2.1.1 before.1.1 :=
  ⟨world_beacons (.inr (.advanceOwner owner phase)) before result reached,
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.stable_existing _ _
      (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.advance_owner owner phase before result reached)⟩

private theorem auxiliary (work : StateT RegistrationServerRoleBackend.State ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (reached : result ∈ support ((Component.ServerAccept.auxiliary work).run before)) : Retains result.2.1.1 before.1.1 := by
  dsimp only [Component.ServerAccept.auxiliary, Component.finishNative, nativeWork, StateT.run] at reached
  simp only [Functor.map_map, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact retains_refl _

private theorem provider (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (reached : result ∈ support ((Component.provider work).run before)) : Retains result.2.1.1 before.1.1 := by
  dsimp only [Component.provider, cellWork, providerWork, StateT.run] at reached
  rw [simulateQ_map, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact retains_refl _

private theorem routed_kem (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State n source P KemSK)
    (reached : result ∈ support ((routedKem setup selected pairs publicKey challenge exposed query).run before)) :
    Retains result.2.1.1 before.1.1 := by
  cases query with
  | inl request => exact provider _ before result reached
  | inr request =>
      cases request with
      | inl request => exact provider _ before result reached
      | inr key =>
          cases exposed <;>
            simp only [routedKem, kemProvider, Bool.false_eq_true, ite_false, ite_true] at reached <;>
            exact provider _ before result reached

/-- Every actual new-root leaf retains public routes and installed kernels while updating its own root map and receipts. -/
theorem root_leaf (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : State n source P KemSK) (result : Option CellService.Handle × State n source P KemSK)
    (reached : result ∈ support ((rootLeaf hmac index request word).run before)) : Retains result.2.1.1 before.1.1 := by
  have kernels := (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.leaf_fields hmac index request word before result reached).1
  refine ⟨?_, kernels⟩
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · cases word with
    | literal value =>
        simp only [rootLeaf, StateT.run, admitted, ite_true, pure_bind, support_pure, Set.mem_singleton_iff] at reached
        subst result
        rfl
    | atom =>
        simp only [rootLeaf, StateT.run, admitted, ite_true, bind_pure_comp, Functor.map_map, support_map] at reached
        obtain ⟨actual, _, rfl⟩ := reached
        rfl
  · simp only [rootLeaf, StateT.run, admitted, ite_false, pure_bind, support_pure, Set.mem_singleton_iff] at reached
    subst result
    rfl

/-- Root observation appending retains the same reached native routes and kernels. -/
theorem root_program (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : Bool × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((rootProgram hmac index query).run before)) : Retains result.2.2.1.1 before.2.1.1 := by
  simp only [rootProgram, StateT.run, mem_support_bind_iff] at reached
  obtain ⟨actual, called, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact root_leaf hmac index _ _ before.2 actual called

/-- Every actual native program composes the old-kernel relation on its own supported intermediate states. -/
theorem program_retains {J : Type} {spec : OracleSpec J} (work : OracleComp spec A)
    (impl : QueryImpl spec (ServiceM n source P KemSK))
    (body : ∀ query before result, result ∈ support ((impl query).run before) → Retains result.2.1.1 before.1.1)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (reached : result ∈ support ((simulateQ impl work).run before)) : Retains result.2.1.1 before.1.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact retains_refl _
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact retains_trans _ _ _ (ih middle.1 middle.2 result continued) (body query before middle called)

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- The actual Server primitive dictionary retains all public routes and installed kernels on every classical or provider outcome. -/
theorem server_kernel (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.ServerAccept.kernel setup checks representation seed selected pairs
      publicKey challenge exposed query).run before)) : Retains result.2.1.1 before.1.1 := by
  rcases query with (query | query) | query
  · exact auxiliary _ before result reached
  · exact routed_kem setup selected pairs publicKey challenge exposed (.inr query) before result reached
  · change result ∈ support (pure (.None, before) : OracleComp ServiceSpec _) at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    subst result
    exact retains_refl _

/-- The actual request journal changes no public route or installed kernel. -/
theorem journal (request : RegistrationAgreementExecutor.Request)
    (before : State n source P KemSK) (result : Unit × State n source P KemSK)
    (reached : result ∈ support ((Component.ServerAccept.journal request).run before)) : Retains result.2.1.1 before.1.1 := by
  simp only [Component.ServerAccept.journal, StateT.run_bind, get_native_run, put_native_run, pure_bind] at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact retains_refl _

private theorem server_old (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.ServerAccept.old setup checks representation seed selected pairs
      publicKey challenge exposed query).run before)) : Retains result.2.1.1 before.1.1 := by
  simp only [Component.ServerAccept.old, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨logged, called, continued⟩ := reached
  exact retains_trans _ _ _
    (program_retains _ _ (server_kernel setup checks representation seed selected pairs publicKey challenge exposed) logged.2 result continued)
    (journal query.1 before logged called)

private theorem observe_retains (work : ServiceM n source P KemSK A)
    (body : ∀ before result, result ∈ support (work.run before) → Retains result.2.1.1 before.1.1)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> work.run before.2)) :
    Retains result.2.2.1.1 before.2.1.1 := by
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact body before.2 actual called

/-- Every actual Server driver query retains its public routes and old kernels in the same complete observed state. -/
theorem server_driver (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.ServerAccept.driver setup checks representation seed selected pairs
      publicKey challenge exposed rootIndex query).run before)) : Retains result.2.2.1.1 before.2.1.1 := by
  rcases query with query | query
  · simp only [Component.ServerAccept.driver, StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨logged, called, continued⟩ := reached
    exact retains_trans _ _ _ (root_program setup.hmac rootIndex query logged.2 result continued)
      (observe_retains _ (journal (.root (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1))) before logged called)
  · exact observe_retains _ (server_old setup checks representation seed selected pairs publicKey challenge exposed query)
      before result reached

/-- The actual Get returns and installs the same masked native route/kernel state. -/
theorem get_native (before : State n source P KemSK) (result : Native n source P × State n source P KemSK)
    (reached : result ∈ support (getNative.run before)) :
    Retains result.1 before.1.1 ∧ Retains result.2.1.1 before.1.1 := by
  rw [get_native_run, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact ⟨retains_refl _, retains_refl _⟩

/-- Arbitrary platform outcomes retain the same public routes and installed kernels. -/
theorem platform (work : StateT P ProbComp A) (before : State n source P KemSK)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((platformWork work).run before)) : Retains result.2.1.1 before.1.1 :=
  retains_same _ _ (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.platform work before
    ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩ result reached)

/-- Actual optional secret reads retain the same literal provider route and installed kernels. -/
theorem read_kem (handle : Nat) (before : State n source P KemSK) (result : Option KemSK × State n source P KemSK)
    (reached : result ∈ support ((readKem setup selected pairs publicKey challenge handle).run before)) :
    Retains result.2.1.1 before.1.1 :=
  routed_kem setup selected pairs publicKey challenge false (.inr (.inl (.reveal handle))) before result reached

/-- The actual Beacon primitive dictionary supplies its concrete uniform/provider/word preservation on every original outcome. -/
theorem beacon_kernel (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed
      owner oneTime query).run before)) : Retains result.2.1.1 before.1.1 := by
  rcases query with (query | query) | query
  · exact program_retains _ Component.BeaconFinish.beaconCoins (fun coin => uniform coin) before result reached
  · exact routed_kem setup selected pairs publicKey challenge exposed (.inr query) before result reached
  · change result ∈ support (pure (.None, before) : OracleComp ServiceSpec _) at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    subst result
    exact retains_refl _

/-- The actual public hash retains public routes and every installed kernel through its original mask. -/
theorem public_hash (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (result : CtxDigest × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inr (.hash bytes))).run before)) :
    Retains result.2.1.1 before.1.1 :=
  ⟨world_beacons (.inr (.hash bytes)) before result reached,
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.stable_existing _ _
      (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.public_hash bytes before result reached)⟩

/-- Actual route and old-kernel preservation transports every existing client selected-root association. -/
theorem coherent_retains
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (before after : Native n source P)
    (held : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent client before)
    (kept : Retains after before) : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent client after :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing client before after held kept.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers



/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.Retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.Retains

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.retains_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.retains_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.retains_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.retains_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.retains_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.retains_same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.world_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.world_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.advance_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.advance_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.root_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.root_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.root_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.root_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.program_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.program_retains

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.server_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.server_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.journal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.journal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.server_driver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.server_driver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.get_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.get_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.platform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.platform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.read_kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.read_kem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.beacon_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.beacon_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.public_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.public_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.coherent_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.coherent_retains

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.retains_trans includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.existing_trans]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.uniform includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.uniform]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.advance_owner includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.advance_owner]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.root_leaf includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRootState.leaf_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.root_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.root_leaf]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.program_retains includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.retains_trans]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.server_kernel includes [
  support_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.server_driver includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.root_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.platform includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.platform]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.beacon_kernel includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.uniform]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.public_hash includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.public_hash]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.coherent_retains includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing]
