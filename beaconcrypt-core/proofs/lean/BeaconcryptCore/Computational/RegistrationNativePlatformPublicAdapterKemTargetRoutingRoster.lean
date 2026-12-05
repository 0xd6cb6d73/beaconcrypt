-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryKemResources
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryOwnerInvariants
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryScalarRoster
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryOwnerRoster
import BeaconcryptCore.Computational.RegistrationNativeKemRosterAlignmentRun
/-! Owner index equals KEM creation index on the actual archival native source (S-SPEC AM-6). The archival KEM-first experiment selects a private KEM creation index `selected` (the position of the chosen pair in the private pool), while the public designation names an owner index. On the corrected single-runtime native source that the archival KEM world simulates (the packed `RegistrationNativePlatformOrdinaryExperiment.handler`), this module derives, from source callbacks only, that every retained owner at index `c` has private KEM handle `c` and that the pool row `c` holds that owner's genuinely generated pair, whose public half is the owner's stored KEM public key. Owner creation is the only callback that changes the pool length or the roster: all of its failure branches precede the KEM birth, and the birth is followed by an infallible owner append (`RegistrationNativeKemRosterAlignment.create_keeps`). Every other callback, including the shared-platform bundle publication, dynamic writers, Finish and all failure paths, creates no KEM key (`RegistrationNativePlatformOrdinaryKemResources.handler` birth bill zero, transported by `RegistrationNativePlatformOrdinaryKemHandler.query_source`) and keeps the owner metadata. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeRawAdapter (TypedSpec)
open RegistrationNativeWire (Wire)
open PqxdhLiveKemBirth (Pool)
open RegistrationNativeOwnerFields (metadata)
variable {n : Nat} {I KemSK Platform E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

/-- Owner/KEM alignment: the pool has one row per retained owner, each owner's private handle is its own index, and that row is its genuine generated pair with the owner's stored public key. -/
def Aligned (setup : Setup base KemSK) (state : Native) : Prop :=
  RegistrationNativeKemRosterAlignment.Holds state ∧ RegistrationNativePlatformOwnerInvariants.Holds setup state

private theorem pool_keys (baseImpl : QueryImpl base ProbComp)
    (kem : PqxdhKemIndCca.MlKemScheme (baseSpec := base) (SK := KemSK)) (query : PqxdhLiveKemBirth.Query)
    (notCreate : query ≠ .create) (before : Pool KemSK)
    (result : (PqxdhLiveKemBirth.PoolSpec KemSK).Range query × Pool KemSK)
    (supported : result ∈ support ((PqxdhLiveKemBirth.poolImpl baseImpl kem query).run before)) :
    result.2.keys = before.keys := by
  cases query with
  | create => exact False.elim (notCreate rfl)
  | reveal handle =>
      simp only [PqxdhLiveKemBirth.poolImpl, StateT.run, support_pure, Set.mem_singleton_iff] at supported
      cases supported
      rfl
  | decapsulate handle ciphertext =>
      cases found : before.keys[handle]? with
      | none =>
          simp only [PqxdhLiveKemBirth.poolImpl, StateT.run, found, pure_bind,
            support_pure, Set.mem_singleton_iff] at supported
          cases supported
          rfl
      | some pair =>
          simp only [PqxdhLiveKemBirth.poolImpl, StateT.run, found, mem_support_bind_iff,
            support_pure, Set.mem_singleton_iff] at supported
          obtain ⟨reply, _decapsulated, returned⟩ := supported
          cases returned
          rfl

private theorem query_keys (setup : Setup base KemSK) (query : (RegistrationNativeKemCountedProgram.Spec KemSK).Domain)
    (notBorn : ¬ RegistrationNativeKemCountedBirthCaps.Born query) (before : Pool KemSK)
    (result : (RegistrationNativeKemCountedProgram.Spec KemSK).Range query × Pool KemSK)
    (supported : result ∈ support ((RegistrationNativeKemCountedProgram.handler setup.baseImpl setup.kem query).run before)) :
    result.2.keys = before.keys := by
  cases query with
  | inl query =>
    simp only [RegistrationNativeKemCountedProgram.handler, StateT.run_lift, bind_pure_comp, support_map] at supported
    obtain ⟨value, _called, same⟩ := supported
    exact congrArg (fun current => current.2.keys) same.symm
  | inr query =>
    have forgotten : (result.1.1, result.2) ∈ support ((RegistrationNativeKemCountedCapability.draw setup.baseImpl setup.kem query).run before) := by
      rw [← RegistrationNativeKemCountedCapability.actual_forget setup.baseImpl setup.kem query before, support_map]
      exact ⟨_, supported, rfl⟩
    cases query with
    | inl poolQuery =>
      apply pool_keys setup.baseImpl setup.kem poolQuery _ before (result.1.1, result.2) forgotten
      intro same
      subst same
      exact notBorn trivial
    | inr key =>
      simp only [RegistrationNativeKemCountedCapability.draw, StateT.run_lift, bind_pure_comp, support_map] at forgotten
      obtain ⟨value, _called, same⟩ := forgotten
      exact congrArg (fun current => current.2.keys) same.symm

private theorem evaluate_keys (setup : Setup base KemSK) (work : OracleComp (RegistrationNativeKemCountedProgram.Spec KemSK) A)
    (bounded : work.IsQueryBoundP RegistrationNativeKemCountedBirthCaps.Born 0) (before : Pool KemSK) (result : A × Pool KemSK)
    (supported : result ∈ support (RegistrationNativeKemCountedProgram.evaluate setup.baseImpl setup.kem work before)) :
    result.2.keys = before.keys := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [RegistrationNativeKemCountedProgram.evaluate, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at supported
    subst supported
    rfl
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    have notBorn : ¬ RegistrationNativeKemCountedBirthCaps.Born query := by
      rcases bounded.1 with absent | impossible
      · exact absent
      · exact absurd impossible (Nat.lt_irrefl 0)
    have rest : ∀ reply, (next reply).IsQueryBoundP RegistrationNativeKemCountedBirthCaps.Born 0 := by
      intro reply
      simpa only [notBorn, ite_false] using bounded.2 reply
    simp only [RegistrationNativeKemCountedProgram.evaluate, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at supported
    obtain ⟨middle, first, later⟩ := supported
    exact (ih middle.1 (rest middle.1) middle.2 result later).trans (query_keys setup query notBorn before middle first)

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
local notation "typed" => RegistrationNativePlatformOrdinaryKemClientJournal.actual (n := n) setup checks wire route representation created credential
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

private theorem noncreate_pool (query : TypedSpec.Domain) (notCreate : RegistrationNativeRawAdapter.kind query ≠ 1)
    (before after : Native) (previous next : Platform) (reply : TypedSpec.Range query)
    (present : ((reply, after), next) ∈ support (((ordinary query).run before).run previous)) :
    after.pool.keys = before.pool.keys := by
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
  have zero : (if RegistrationNativeRawAdapter.kind query = RegistrationNativePlatformKemHandlerResources.apiClass .birth then 1 else 0) = 0 :=
    ite_eq_right_of_eq_false _ _ (eq_false notCreate)
  rw [zero] at bill
  rw [← poolEq]
  exact evaluate_keys setup _ (bill _ _) before.pool raw ran

private theorem noncreate_metadata (query : TypedSpec.Domain) (notCreate : RegistrationNativeRawAdapter.kind query ≠ 1)
    (before after : Native) (previous next : Platform) (reply : TypedSpec.Range query)
    (present : ((reply, after), next) ∈ support (((ordinary query).run before).run previous)) :
    after.beacons.map metadata = before.beacons.map metadata := by
  obtain ⟨tail, extended⟩ := RegistrationNativePlatformOrdinaryOwnerRoster.handler setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer query before after previous next reply present
  have notCreateCommand : ∀ edPin mlPin keyId, query ≠ .inr (.create edPin mlPin keyId) := by
    intro edPin mlPin keyId same
    subst same
    exact notCreate rfl
  have lengths := RegistrationNativePlatformOrdinaryScalarRoster.noncreate_length setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer query notCreateCommand before after previous next reply present
  have mapped := congrArg List.length extended
  simp only [List.length_map, List.length_append, lengths] at mapped
  have empty : tail = [] := List.eq_nil_of_length_eq_zero (by simpa using mapped)
  rw [extended, empty, List.append_nil]

omit primitive in
private theorem metadata_holds (before after : Native) (prior : RegistrationNativeKemRosterAlignment.Holds before)
    (keys : after.pool.keys = before.pool.keys) (owners : after.beacons.map metadata = before.beacons.map metadata) :
    RegistrationNativeKemRosterAlignment.Holds after := by
  have lengthEq : after.beacons.length = before.beacons.length := by
    simpa only [List.length_map] using congrArg List.length owners
  refine ⟨by rw [keys, lengthEq]; exact prior.1, ?_⟩
  intro index owner found
  have mapped : (before.beacons.map metadata)[index]? = some (metadata owner) := by
    rw [← owners, List.getElem?_map, found]
    rfl
  rw [List.getElem?_map] at mapped
  cases old : before.beacons[index]? with
  | none => simp [old] at mapped
  | some previousOwner =>
    simp only [old, Option.map_some, Option.some.injEq] at mapped
    have handle : previousOwner.kemHandle = owner.kemHandle := congrArg (fun current => current.kemHandle) mapped
    exact handle ▸ prior.2 index previousOwner old

/-- Every packed actual archival native callback preserves owner/KEM alignment. -/
theorem typed_aligned (query : TypedSpec.Domain) (before : Native × Platform)
    (result : TypedSpec.Range query × (Native × Platform)) (prior : Aligned setup before.1)
    (supported : result ∈ support ((typed query).run before)) : Aligned setup result.2.1 := by
  simp only [RegistrationNativePlatformOrdinaryKemClientJournal.actual, RegistrationNativePlatformPackedState.pack, StateT.run,
    support_map] at supported
  obtain ⟨actual, called, equal⟩ := supported
  cases equal
  have owners := RegistrationNativePlatformOrdinaryOwnerInvariants.handler setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer query before.1 actual.1.2 before.2 actual.2 actual.1.1 prior.2 called
  refine ⟨?_, owners⟩
  by_cases creating : RegistrationNativeRawAdapter.kind query = 1
  · have shape : ∃ edPin mlPin keyId, query = .inr (.create edPin mlPin keyId) := by
      cases query with
      | inl coin => cases creating
      | inr command => cases command <;> first | exact ⟨_, _, _, rfl⟩ | cases creating
    obtain ⟨edPin, mlPin, keyId, rfl⟩ := shape
    have native := RegistrationNativePlatformHashReceipt.native_support RegistrationNativePlatformMldsaProgram.coins _ _ before.2 actual.2 called
    exact RegistrationNativeKemRosterAlignmentRun.handler_keeps setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
      route representation created credential _ before.1 (actual.1.1, actual.1.2) prior.1 native
  · exact metadata_holds before.1 actual.1.2 prior.1
      (noncreate_pool setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query creating before.1 actual.1.2 before.2 actual.2 actual.1.1 called)
      (noncreate_metadata setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query creating before.1 actual.1.2 before.2 actual.2 actual.1.1 called)

/-- The complete actual full-ledger archival native run preserves owner/KEM alignment, for every mode, failure and refused send. -/
theorem run_aligned (crypto : Pqxdh.Crypto) (ledger : Wire) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) A) (before : Native × Platform)
    (prior : Aligned setup before.1) (result : A × (RegistrationNativeLedger.State × (Native × Platform)))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run crypto ledger serverKeyId bounds typed mode work before)) :
    Aligned setup result.2.2.1 := by
  rw [RegistrationNativeFullCompiler.compile_run, support_map] at supported
  obtain ⟨middle, called, equal⟩ := supported
  cases equal
  exact OracleComp.simulateQ_run_preserves_inv_of_query typed (fun current => Aligned setup current.1)
    (fun query current valid next reached => typed_aligned setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query current next valid reached)
    _ before prior middle called

omit primitive in
/-- Actual generated startup is aligned. -/
theorem start_aligned (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (started : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId)) :
    Aligned setup initial.state :=
  ⟨RegistrationNativeKemRosterAlignmentRun.start_holds setup source ensureInit identityIndex serverKeyId initial started,
    RegistrationNativeKemBirthRun.start_holds setup source ensureInit identityIndex serverKeyId initial started,
    RegistrationNativePrekeyCoherence.start setup ensureInit identityIndex serverKeyId initial started⟩

omit primitive in
/-- AM-6 on the actual archival native source: in every aligned state, the owner at index `c` has private KEM handle `c` and pool row `c` is its genuinely generated pair with the owner's stored public key. -/
theorem owner_row (state : Native) (aligned : Aligned setup state) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (found : state.beacons[index]? = some owner) :
    owner.kemHandle = index ∧ ∃ pair, state.pool.keys[index]? = some pair ∧ pair.1 = owner.kemPublic ∧
      pair ∈ support (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen) := by
  have handle := aligned.1.2 index owner found
  obtain ⟨pair, row, publicKey⟩ := aligned.2.1.2 owner (List.mem_of_getElem? found)
  rw [handle] at row
  exact ⟨handle, pair, row, publicKey, aligned.2.1.1 pair (List.mem_of_getElem? row)⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.Aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.Aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.typed_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.typed_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.run_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.run_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.start_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.start_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.owner_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.owner_row
