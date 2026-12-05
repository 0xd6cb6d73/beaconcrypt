-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientClassBills
/-! KEM pool growth through every actual callback of the maintained logged dispatcher. The private KEM pool of the native source state gains a row only through the private KEM creation request (`PqxdhLiveKemBirth.created` appends exactly one generated pair); decapsulation, reveal and encapsulation keep the key list. The existing per-callback creation bill of the packed ordinary native handler (`RegistrationNativePlatformOrdinaryKemResources.handler`: at most one creation for a typed Beacon constructor callback and none for any other callback, including Build, Finish, bundle publication, dynamic writers and every failure path) therefore bounds the pool growth of one typed callback by one for a constructor and zero otherwise. The configured typed callback is rewritten to that handler by the extracted-handler source equation; the raw decoder issues at most one typed constructor callback and only for a raw constructor command (`RegistrationNativeRawAdapter.query_bound`); the low parser forwards each low query as one raw query of the same class; and the joint logged callback has the core callback as its exact native marginal (`LiveDisclosureRootJoint.core_marginal`). Hence a low callback grows the pool by at most one if it is a constructor callback (`LiveFsClientClassBills.LowKind 1`) and keeps its length otherwise. These are operational facts of the actual source, not cryptographic bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeRawAdapter (TypedSpec)
open RegistrationNativeWire (Wire)
open PqxdhLiveKemBirth (Pool)

section Ordinary
variable {n : Nat} {I KemSK Platform E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

private theorem pool_length (baseImpl : QueryImpl base ProbComp)
    (kem : PqxdhKemIndCca.MlKemScheme (baseSpec := base) (SK := KemSK)) (query : PqxdhLiveKemBirth.Query) (before : Pool KemSK)
    (result : (PqxdhLiveKemBirth.PoolSpec KemSK).Range query × Pool KemSK)
    (supported : result ∈ support ((PqxdhLiveKemBirth.poolImpl baseImpl kem query).run before)) :
    result.2.keys.length ≤ before.keys.length + (match query with | .create => 1 | _ => 0) := by
  cases query with
  | create =>
      simp only [PqxdhLiveKemBirth.poolImpl, StateT.run, support_map, Set.mem_image] at supported
      obtain ⟨pair, _generated, rfl⟩ := supported
      simp [PqxdhLiveKemBirth.created, PqxdhLiveKemBirth.record]
  | reveal handle =>
      simp only [PqxdhLiveKemBirth.poolImpl, StateT.run, support_pure, Set.mem_singleton_iff] at supported
      cases supported
      simp [PqxdhLiveKemBirth.record]
  | decapsulate handle ciphertext =>
      cases found : before.keys[handle]? with
      | none =>
          simp only [PqxdhLiveKemBirth.poolImpl, StateT.run, found, pure_bind,
            support_pure, Set.mem_singleton_iff] at supported
          cases supported
          simp [PqxdhLiveKemBirth.record]
      | some pair =>
          simp only [PqxdhLiveKemBirth.poolImpl, StateT.run, found, mem_support_bind_iff,
            support_pure, Set.mem_singleton_iff] at supported
          obtain ⟨reply, _decapsulated, returned⟩ := supported
          cases returned
          simp [PqxdhLiveKemBirth.record]

private theorem query_length (setup : Setup base KemSK) (query : (RegistrationNativeKemCountedProgram.Spec KemSK).Domain)
    (before : Pool KemSK)
    (result : (RegistrationNativeKemCountedProgram.Spec KemSK).Range query × Pool KemSK)
    (supported : result ∈ support ((RegistrationNativeKemCountedProgram.handler setup.baseImpl setup.kem query).run before)) :
    result.2.keys.length ≤ before.keys.length + (if RegistrationNativeKemCountedBirthCaps.Born query then 1 else 0) := by
  cases query with
  | inl query =>
    simp only [RegistrationNativeKemCountedProgram.handler, StateT.run_lift, bind_pure_comp, support_map] at supported
    obtain ⟨value, _called, same⟩ := supported
    rw [← same]
    exact Nat.le_add_right _ _
  | inr query =>
    have forgotten : (result.1.1, result.2) ∈ support ((RegistrationNativeKemCountedCapability.draw setup.baseImpl setup.kem query).run before) := by
      rw [← RegistrationNativeKemCountedCapability.actual_forget setup.baseImpl setup.kem query before, support_map]
      exact ⟨_, supported, rfl⟩
    cases query with
    | inl poolQuery =>
      have grown := pool_length setup.baseImpl setup.kem poolQuery before (result.1.1, result.2) forgotten
      cases poolQuery <;> simpa [RegistrationNativeKemCountedBirthCaps.Born] using grown
    | inr key =>
      simp only [RegistrationNativeKemCountedCapability.draw, StateT.run_lift, bind_pure_comp, support_map] at forgotten
      obtain ⟨value, _called, same⟩ := forgotten
      rw [show result.2 = before from congrArg Prod.snd same.symm]
      exact Nat.le_add_right _ _

private theorem evaluate_length (setup : Setup base KemSK) (work : OracleComp (RegistrationNativeKemCountedProgram.Spec KemSK) A)
    (cap : Nat) (bounded : work.IsQueryBoundP RegistrationNativeKemCountedBirthCaps.Born cap) (before : Pool KemSK)
    (result : A × Pool KemSK)
    (supported : result ∈ support (RegistrationNativeKemCountedProgram.evaluate setup.baseImpl setup.kem work before)) :
    result.2.keys.length ≤ before.keys.length + cap := by
  induction work using OracleComp.inductionOn generalizing cap before result with
  | pure value =>
    simp only [RegistrationNativeKemCountedProgram.evaluate, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at supported
    subst supported
    exact Nat.le_add_right _ _
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    simp only [RegistrationNativeKemCountedProgram.evaluate, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at supported
    obtain ⟨middle, first, later⟩ := supported
    have grown := query_length setup query before middle first
    by_cases born : RegistrationNativeKemCountedBirthCaps.Born query
    · have positive : 0 < cap := bounded.1.resolve_left (not_not.mpr born)
      have rest := bounded.2 middle.1
      simp only [born, ↓reduceIte] at rest grown
      have tail := ih middle.1 (cap - 1) rest middle.2 result later
      omega
    · have rest := bounded.2 middle.1
      simp only [born, ↓reduceIte] at rest grown
      have tail := ih middle.1 cap rest middle.2 result later
      omega

private theorem adapter_bound (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query).IsQueryBoundP
      (fun raw => (if RegistrationNativeLedgerCaps.coreKind raw = 1 then 1 else 0) = 1)
      (if RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.LowKind 1 query then 1 else 0) := by
  rcases query with (coin | command) | refused
  · simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter]
    refine (isQueryBoundP_query_iff ..).mpr ?_
    intro hit
    simp_all [RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.LowKind,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore]
  · simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter]
    refine (isQueryBoundP_query_iff ..).mpr ?_
    intro hit
    simp_all [RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.LowKind,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore]
  · cases refused <;>
    · simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter]
      refine (isQueryBoundP_query_iff ..).mpr ?_
      intro hit
      simp_all [RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.LowKind,
        RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery]

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : Wire)
variable (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
variable (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
variable (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
local notation "ordinary" => RegistrationNativePlatformOrdinaryExperiment.handler (n := n) setup checks wire route representation created source credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer

/-- One actual packed ordinary native callback adds at most one KEM pool row, and only for a Beacon constructor callback. -/
theorem ordinary_pool (query : TypedSpec.Domain)
    (before after : Native) (previous next : Platform) (reply : TypedSpec.Range query)
    (present : ((reply, after), next) ∈ support (((ordinary query).run before).run previous)) :
    after.pool.keys.length ≤ before.pool.keys.length + (if RegistrationNativeRawAdapter.kind query = 1 then 1 else 0) := by
  have packed : (reply, (after, next)) ∈ support ((RegistrationNativePlatformPackedState.pack (ordinary query)).run (before, previous)) := by
    simp only [RegistrationNativePlatformPackedState.pack, StateT.run, support_map]
    exact ⟨_, present, rfl⟩
  have counted : (reply, RegistrationNativePlatformKemCountedBundle.project (after, next)) ∈ support
      ((RegistrationNativePlatformKemCountedProgram.execute setup
        (RegistrationNativePlatformOrdinaryKemHandler.handler setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer query)).run
            (RegistrationNativePlatformKemCountedBundle.project (before, previous))) := by
    rw [RegistrationNativePlatformOrdinaryKemHandler.query_source, support_map]
    exact ⟨_, packed, rfl⟩
  simp only [RegistrationNativePlatformKemCountedProgram.execute, StateT.run, support_map] at counted
  obtain ⟨raw, ran, same⟩ := counted
  have poolEq : raw.2 = after.pool := congrArg (fun result => result.2.2) same
  have bill := RegistrationNativePlatformOrdinaryKemResources.handler (n := n) setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer .birth query
  rw [← poolEq]
  exact evaluate_length setup _ _ (bill _ _) before.pool raw ran

end Ordinary

variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

/-- The exact packed configured typed callback adds at most one KEM pool row, and only for a Beacon constructor callback. -/
theorem typed_pool (query : TypedSpec.Domain) (before : Native × P) (result : TypedSpec.Range query × (Native × P))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential query).run before)) :
    result.2.1.pool.keys.length ≤ before.1.pool.keys.length + (if RegistrationNativeRawAdapter.kind query = 1 then 1 else 0) := by
  simp only [RegistrationNativePlatformPublicAdapterAuditModel.typed, RegistrationNativePlatformPackedState.pack,
    StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  unfold RegistrationNativePlatformPublicAdapterRawModel.typed at called
  rw [RegistrationNativePlatformExtractedExperiment.handler_source setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created source credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    configuration.sealLength configuration.openLength configuration.converted configuration.edFunctional] at called
  exact ordinary_pool setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    query before.1 actual.1.2 before.2 actual.2 actual.1.1 called

/-- The literal raw decoder adds at most one KEM pool row, and only for a raw Beacon constructor command, including malformed pins. -/
theorem raw_pool (query : RegistrationNativeInterface.Spec.Domain) (count : Nat)
    (before : Native × P) (result : RegistrationNativeInterface.Spec.Range query × (Native × P))
    (prior : before.1.pool.keys.length ≤ count)
    (supported : result ∈ support ((RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformPublicAdapterDispatcherCore.native configuration created credential query)).run before)) :
    result.2.1.pool.keys.length ≤ count + (if RegistrationNativeLedgerCaps.coreKind query = 1 then 1 else 0) := by
  have expanded : RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformPublicAdapterDispatcherCore.native (n := n) configuration created credential query) =
      simulateQ (RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential)
        (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire query) := by
    unfold RegistrationNativePlatformPublicAdapterDispatcherCore.native RegistrationNativePlatformPublicAdapterRawModel.raw
    rw [QueryImpl.apply_compose, RegistrationNativePlatformPackedState.simulate_pack]
    rfl
  rw [expanded] at supported
  have bounded := RegistrationNativeRawAdapter.query_bound RegistrationNativeConcreteCodec.wire query 1
  refine RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.counted
    (RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential)
    (fun typed => if RegistrationNativeRawAdapter.kind typed = 1 then 1 else 0) (fun typed => by split <;> omega)
    (fun k current => current.1.pool.keys.length ≤ k) (fun k d current held => by omega)
    (fun typed k current held reached called => by
      have grown := typed_pool configuration created credential typed current reached called
      omega)
    _ _ ((isQueryBoundP_congr_pred (fun typed => ?_)).mp bounded) count before prior result supported
  by_cases hit : RegistrationNativeRawAdapter.kind typed = 1 <;> simp [hit]

/-- The full low parser adds at most one KEM pool row, and only for a low Beacon constructor callback. -/
theorem core_pool (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (count : Nat)
    (before : Native × P) (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (Native × P))
    (prior : before.1.pool.keys.length ≤ count)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential query).run before)) :
    result.2.1.pool.keys.length ≤
      count + (if RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.LowKind 1 query then 1 else 0) := by
  unfold RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel at supported
  rw [QueryImpl.apply_compose] at supported
  exact RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.counted
    (fun raw => RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformPublicAdapterDispatcherCore.native configuration created credential raw))
    (fun raw => if RegistrationNativeLedgerCaps.coreKind raw = 1 then 1 else 0) (fun raw => by split <;> omega)
    (fun k current => current.1.pool.keys.length ≤ k) (fun k d current held => by omega)
    (fun raw k current held reached called => raw_pool configuration created credential raw k current reached held called)
    _ _ (adapter_bound query) count before prior result supported

variable [PublicWrapperPlatform.CryptoOperations]
local notation "Logged" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential

/-- Every supported maintained logged callback adds at most one KEM pool row to its native state, and only for a low Beacon constructor callback. -/
theorem logged_pool (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : Logged) (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × Logged) (count : Nat)
    (prior : before.1.1.1.1.pool.keys.length ≤ count)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler
      configuration created credential query).run before)) :
    result.2.1.1.1.1.pool.keys.length ≤
      count + (if RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.LowKind 1 query then 1 else 0) := by
  have projected : (result.1, result.2.1.1.1) ∈ support ((fun actual => (actual.1, actual.2.1.1.1)) <$>
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before) := by
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.core_marginal] at projected
  exact core_pool configuration created credential query count before.1.1.1 (result.1, result.2.1.1.1) prior projected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.ordinary_pool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.ordinary_pool

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.typed_pool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.typed_pool

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.raw_pool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.raw_pool

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.core_pool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.core_pool

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.logged_pool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.logged_pool
