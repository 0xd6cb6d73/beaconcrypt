-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceFinishLifetime
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentTypedWord

/-! Actual ordinary command leaves retain private owner identities; pool growth is transported on the same reached state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativeBeaconFrontend (Owner)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A E : Type} {base : OracleSpec I}

/-- A retained actual ordered handle list and same-state pool lifetime transport the internal range property. -/
theorem owner_handles_transport (before after : State n source P KemSK)
    (held : OwnerHandles before.1.1.beacons before.1.2.1.1.keys.length)
    (handles : after.1.1.beacons.map Owner.kemHandle = before.1.1.beacons.map Owner.kemHandle)
    (provider : ProviderExtends before.1.2.1 after.1.2.1) :
    OwnerHandles after.1.1.beacons after.1.2.1.1.keys.length := by
  obtain ⟨extra, keys⟩ := provider.1
  have grows : before.1.2.1.1.keys.length ≤ after.1.2.1.1.keys.length := by
    rw [keys, List.length_append]
    exact Nat.le_add_right _ _
  have transported := owner_handles_mono before.1.1.beacons _ _ held grows
  simpa only [OwnerHandles, handles] using transported

/-- Arbitrary actual World work changes its real lower World while retaining the native private owners. -/
theorem world_owner_frame (work : StateT (RecordState n) (OracleComp ServiceSpec) A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((worldWork work).run before)) :
    result.2.1.1.beacons = before.1.1.beacons := by
  simp only [worldWork, nativeWork, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  rfl

/-- Actual platform callbacks keep the private owner list while retaining their real platform and coin effects. -/
theorem platform_owner_frame (work : StateT P ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((platformWork work).run before)) :
    result.2.1.1.beacons = before.1.1.beacons := by
  simp only [platformWork, nativeWork, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  rfl

/-- The actual masked World query never restores or replaces the private native owner list. -/
theorem world_query_owner_frame (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (before : State n source P KemSK)
    (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.World.maskedQueries query).run before)) :
    result.2.1.1.beacons = before.1.1.beacons := by
  simp only [Component.World.maskedQueries, Component.finishNative, Component.World.queries,
    worldWork, nativeWork, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  rfl

/-- Actual local owner frames compose through arbitrary adaptive service work on the full reached state. -/
theorem service_owner_program {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (ServiceM n source P KemSK))
    (frames : ∀ query before result, result ∈ support ((implementation query).run before) →
      result.2.1.1.beacons = before.1.1.beacons)
    (work : OracleComp spec A) (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    result.2.1.1.beacons = before.1.1.beacons := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact (ih reply middle result continued).trans (frames query before (reply, middle) queried)

/-- Every real classical coin program retains owners without discarding any original draw. -/
theorem beacon_coins_owner_frame (work : ProbComp A) (before : State n source P KemSK)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ Component.BeaconFinish.beaconCoins work).run before)) :
    result.2.1.1.beacons = before.1.1.beacons := by
  apply service_owner_program _ _ work before result supported
  intro query entering returned returnedSupported
  exact world_query_owner_frame (.inl query) entering returned returnedSupported

/-- The actual provider compiler retains the complete entering native state on the same supported result. -/
theorem component_provider_native_frame
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support (Component.provider work before)) :
    result.2.1.1 = before.1.1 := by
  obtain ⟨original, _, rfl⟩ := component_provider_supported work before result supported
  rfl

/-- Routed provider keys, phase and actual replies may advance while native private owners remain the same. -/
theorem component_routed_owner_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.routedKem setup selected pairs publicKey challenge exposed query).run before)) :
    result.2.1.1.beacons = before.1.1.beacons := by
  rcases query with (query | query)
  · cases query <;> exact congrArg (fun native => native.beacons) (component_provider_native_frame _ before result supported)
  · cases query with
    | inl query => exact congrArg (fun native => native.beacons) (component_provider_native_frame _ before result supported)
    | inr key =>
      cases exposed <;> exact congrArg (fun native => native.beacons) (component_provider_native_frame _ before result supported)

/-- Known, selected-atom and refused root leaves retain owners while their actual cache and root table advance. -/
theorem root_leaf_owner_frame (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : State n source P KemSK) (result : Option CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((rootLeaf hmac index request word).run before)) :
    result.2.1.1.beacons = before.1.1.beacons := by
  simp only [rootLeaf, StateT.run] at supported
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [ite_eq_left admitted] at supported
    cases word with
    | literal value =>
      simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
      subst result
      rfl
    | atom =>
      rw [mem_support_bind_iff] at supported
      obtain ⟨reply, _, supported⟩ := supported
      simp only [support_pure, Set.mem_singleton_iff] at supported
      subst result
      cases reply.1 <;> rfl
  · rw [ite_eq_right admitted] at supported
    simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl

/-- Actual root observations retain the same private owners at the full reached observed Word. -/
theorem root_program_owner_frame (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : Bool × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((rootProgram hmac index query).run before)) :
    result.2.2.1.1.beacons = before.2.1.1.beacons := by
  simp only [rootProgram, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, reached⟩, queried, supported⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact root_leaf_owner_frame hmac index _ _ before.2 (reply, reached) queried


variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (exposed : Bool)

/-- The actual typed coin case retains the native owner list and the original observed/full-state ABI. -/
theorem typed_coin_owner_frame (query : unifSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : unifSpec.Range query × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inl query)).run before)) :
    result.2.2.1.1.beacons = before.2.1.1.beacons := by
  simp only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact world_query_owner_frame (.inl query) before.2 actual actualSupported

/-- Typed Create uses its actual fresh allocated handle and same reached pool; no caller allocation invariant is added. -/
theorem typed_create_owner_handles (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : OwnerHandles before.2.1.1.beacons before.2.1.2.1.1.keys.length)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.create edPin mlPin keyId)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.create edPin mlPin keyId))).run before)) :
    OwnerHandles result.2.2.1.1.beacons result.2.2.1.2.1.1.keys.length := by
  simp only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact create_handles cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge edPin mlPin keyId before.2 held actual actualSupported

/-- Typed Bundle preserves the internal owner range through the literal byte-result map and original full state. -/
theorem typed_bundle_owner_handles (index : Nat)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : OwnerHandles before.2.1.1.beacons before.2.1.2.1.1.keys.length)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.bundle index)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.bundle index))).run before)) :
    OwnerHandles result.2.2.1.1.beacons result.2.2.1.2.1.1.keys.length := by
  change result ∈ support ((Component.Commands.liftObserved (_ <$> Component.BeaconBundle.bundle cfg.setup cfg.checks
    cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer index)).run before) at supported
  simp only [Component.Commands.lift_observed_run, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact bundle_handles cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge cfg.writer index before.2 held actual actualSupported

/-- Typed Finish uses the same observed full-state lifetime and actual ordered handles, with arbitrary entering observations. -/
theorem typed_finish_owner_handles (index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : OwnerHandles before.2.1.1.beacons before.2.1.2.1.1.keys.length)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.finish index packet)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.finish index packet))).run before)) :
    OwnerHandles result.2.2.1.1.beacons result.2.2.1.2.1.1.keys.length :=
  owner_handles_transport before.2 result.2.2 held
    (finish_observed_handles cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed rootIndex index packet before result supported)
    (finish_observed_provider_lifetime cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed rootIndex index packet before result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_transport

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_owner_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_owner_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_owner_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_owner_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_owner_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_owner_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_owner_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_owner_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_owner_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_owner_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_native_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_native_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_routed_owner_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_routed_owner_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_owner_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_owner_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_owner_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_owner_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_coin_owner_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_coin_owner_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_create_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_create_owner_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_bundle_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_bundle_owner_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_finish_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_finish_owner_handles

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_transport includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_mono]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_owner_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_owner_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_owner_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_native_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_supported]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_routed_owner_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_native_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_owner_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_owner_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_coin_owner_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_owner_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_create_owner_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_handles]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_bundle_owner_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.bundle_handles]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_finish_owner_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_transport,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_handles,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_provider_lifetime]
