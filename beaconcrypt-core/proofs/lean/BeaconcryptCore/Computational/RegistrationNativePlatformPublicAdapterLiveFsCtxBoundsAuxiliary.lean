-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsRecords
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRoot

/-! Original cell/provider/root work retains the same full changing state and original ambient sampling but performs no CTX hash, selected seal or raw opening. Actual public and response hashes each contribute one hash class. Current native masks and passive receipts retain their real effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

/-- Every actual cell/coin computation has zero CTX-class cost, retaining its complete entering and reached Word. -/
theorem cell_work_class (kind : QueryClass)
    (work : StateT (State n source P KemSK) (OracleComp (Spec + unifSpec)) A) (before : State n source P KemSK) :
    ((Component.cellWork work).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  exact cells_service_bound kind (work.run before)

/-- The original private provider may change its complete pool/phase and optional reply; its actual coins add no CTX resource. -/
theorem provider_class (kind : QueryClass)
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A) (before : State n source P KemSK) :
    ((Component.provider work).run before).IsQueryBoundP (servicePredicate kind) 0 :=
  cell_work_class kind (providerWork work) before

/-- Every configured exposed/ordinary KEM branch is covered at every entering state without a Sample or primitive-bound premise. -/
theorem routed_kem_class {I : Type} {base : OracleSpec I} (kind : QueryClass)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain) (before : State n source P KemSK) :
    ((Component.routedKem setup selected pairs publicKey challenge exposed query).run before).IsQueryBoundP (servicePredicate kind) 0 :=
  cell_work_class kind _ before

/-- The actual optional KEM read uses that same configured provider and adds no CTX resource. -/
theorem read_kem_class {I : Type} {base : OracleSpec I} (kind : QueryClass)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (handle : Nat) (before : State n source P KemSK) :
    ((Component.readKem setup selected pairs publicKey challenge handle).run before).IsQueryBoundP (servicePredicate kind) 0 :=
  routed_kem_class kind setup selected pairs publicKey challenge false _ before

/-- Root cache hits, the selected ordinal and ordinary fresh root draws all have zero CTX-class cost. -/
theorem memo_root_class (kind : QueryClass) (index : Nat) (message : PqxdhCorrelatedExtractFamily.Message)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH) :
    ((root index message).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  simp only [root, StateT.run]
  cases before.1 message with
  | some handle => exact isQueryBoundP_pure (servicePredicate kind) _ _
  | none =>
    dsimp only
    split
    · exact isQueryBoundP_pure (servicePredicate kind) _ _
    · simpa only [bind_pure_comp, isQueryBoundP_map_iff] using
        coins_service_bound kind ($ᵗ PqxdhSecretInputKdf.RootOutput)

/-- Literal, absent and atom root leaves retain their pre-call receipts and actual root table without CTX requests. -/
theorem root_leaf_class (kind : QueryClass) (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word) (before : State n source P KemSK) :
    ((rootLeaf hmac index request word).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · cases word with
    | literal value => simp only [rootLeaf, StateT.run, admitted, ite_true, pure_bind]; exact isQueryBoundP_pure (servicePredicate kind) _ _
    | atom =>
      simpa only [rootLeaf, StateT.run, admitted, ite_true, bind_pure_comp, isQueryBoundP_map_iff] using
        memo_root_class kind index (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message request) before.2
  · simp only [rootLeaf, StateT.run, admitted, ite_false, pure_bind]
    exact isQueryBoundP_pure (servicePredicate kind) _ _

/-- The actual root interpreter preserves every per-call observation and returns the original Bool at zero CTX cost. -/
theorem root_query_class (kind : QueryClass) (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((rootProgram hmac index query).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  simpa only [rootProgram, StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using
    root_leaf_class kind hmac index (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) query.2 before.2

/-- Arbitrary adaptive root programs keep their complete result, observations and Word, with no source cap or caller budget. -/
theorem root_program_class (kind : QueryClass) (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec A)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((simulateQ (rootProgram hmac index) work).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  have bound := state_class_bound (fun _ => False) (servicePredicate kind) (rootProgram hmac index) work 0 0
    (isQueryBoundP_false work 0) (fun query state => by
      simpa only [ite_false] using root_query_class kind hmac index query state) before
  simpa only [Nat.zero_mul] using bound

/-- Actual public hashing is exactly one literal hash-class request and no selected seal or opening. -/
theorem public_hash_class (kind : QueryClass) (bytes : Pqxdh.Bytes) (before : RecordState n) :
    ((publicHash bytes).run before).IsQueryBoundP (servicePredicate kind) (match kind with | .hash => 1 | _ => 0) := by
  simp only [publicHash, StateT.run, bind_pure_comp, isQueryBoundP_map_iff]
  apply ctx_service_bound
  cases kind <;> rw [Known.hash, isQueryBoundP_query_iff]
  · intro _counted; exact Nat.zero_lt_succ 0
  · intro counted; change False at counted; contradiction
  · intro counted; change False at counted; contradiction

/-- The original full-Word public hash publishes its same reached state without another query. -/
theorem hash_word_class (kind : QueryClass) (bytes : Pqxdh.Bytes) (before : State n source P KemSK) :
    ((hashWord bytes).run before).IsQueryBoundP (servicePredicate kind) (match kind with | .hash => 1 | _ => 0) :=
  world_work_class_bound kind (publicHash bytes) _ (public_hash_class kind bytes) before

/-- The actual response hash retains its original precharge and the same one hash request. -/
theorem response_hash_class (kind : QueryClass) (bytes : Pqxdh.Bytes) (before : State n source P KemSK) :
    ((responseHash bytes).run before).IsQueryBoundP (servicePredicate kind) (match kind with | .hash => 1 | _ => 0) := by
  simp only [responseHash, world_work_run, isQueryBoundP_map_iff]
  convert effects_class_bound kind (.inr (.hash bytes)) before.1.1.server.world.world using 1 <;> rfl

/-- The original Get mask retains the full actual Native and emits no resource query. -/
theorem native_get_class (kind : QueryClass) (before : State n source P KemSK) :
    ((getNative (n := n) (source := source) (P := P) (KemSK := KemSK)).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  simp only [getNative, nativeWork, StateT.run, map_pure]
  exact isQueryBoundP_pure (servicePredicate kind) _ _

/-- The original Put mask commits exactly the supplied Native without adding a query. -/
theorem native_put_class (kind : QueryClass) (after : Native n source P) (before : State n source P KemSK) :
    ((putNative after).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  simp only [putNative, nativeWork, StateT.run, map_pure]
  exact isQueryBoundP_pure (servicePredicate kind) _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cell_work_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cell_work_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.provider_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.provider_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.routed_kem_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.routed_kem_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.read_kem_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.read_kem_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.memo_root_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.memo_root_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.root_leaf_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.root_leaf_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.root_query_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.root_query_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.root_program_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.root_program_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.public_hash_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.public_hash_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.hash_word_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.hash_word_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.response_hash_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.response_hash_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.native_get_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.native_get_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.native_put_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.native_put_class

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.routed_kem_class includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cell_work_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.root_leaf_class includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.memo_root_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.root_program_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.root_query_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.state_class_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.response_hash_class includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.effects_class_bound]
