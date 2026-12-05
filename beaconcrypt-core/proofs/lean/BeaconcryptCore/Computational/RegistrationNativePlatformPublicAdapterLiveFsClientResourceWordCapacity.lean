-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel
/-! Actual Word root-model execution preserves the private-birth capacity under arbitrary root replies and caches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates (Creates)
variable {n : Nat} {I KemSK E P Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "State" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
private theorem pure_apply {T A : Type} (value : A) (before : T) :
    (pure value : StateT T ProbComp A) before = pure (value, before) := rfl
private theorem pool_length (exposed : Bool) (query : PqxdhLiveKemBirth.Query)
    (before : State) (result : (RegistrationNativeSecretWordKemInterface.WordPoolSpec KemSK).Range query × State)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed
      (.inr (.inl (.inl (.inr (.inl query)))))).run before)) :
    result.2.1.2.1.1.keys.length = before.1.2.1.1.keys.length +
      (if Creates (n := n) (source := source) (E := E) (KemSK := KemSK) (.inr (.inl (.inl (.inr (.inl query))))) then 1 else 0) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
    StateT.run, Functor.map_map, support_map] at called
  obtain ⟨actual, supported, rfl⟩ := called
  cases query <;> simpa only [Creates, RegistrationNativeSecretWordKemEarlyKeys.Creates, ite_true, ite_false] using
    (RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.step_length setup selected pairs publicKey challenge _ before.1.2.1 actual supported)
/-- Every actual root-model callback counts exactly its private birth and frames the pool across arbitrary root/cache effects. -/
theorem step_length (exposed : Bool) (query : (WordSpec).Domain) (before : State) (result : (WordSpec).Range query × State)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed query).run before)) :
    result.2.1.2.1.1.keys.length = before.1.2.1.1.keys.length + (if Creates (KemSK := KemSK) query then 1 else 0) := by
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | request) | hmacQuery)
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
      StateT.run, Functor.map_map, support_map] at called
    obtain ⟨actual, _, rfl⟩ := called
    simp only [Creates, ite_false, Nat.add_zero]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other,
      StateT.run, Functor.map_map, support_map] at called
    obtain ⟨actual, _, rfl⟩ := called
    simp only [Creates, ite_false, Nat.add_zero]
  · exact pool_length setup ambient selected pairs publicKey challenge candidate root exposed poolQuery before result called
  · cases exposed <;> simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      StateT.run, StateT.lift, Bool.false_eq_true, ite_false, ite_true, Functor.map_map, support_map] at called
    all_goals try simp only [bind_pure_comp, Functor.map_map, support_map] at called
    all_goals obtain ⟨actual, supported, rfl⟩ := called
    · obtain ⟨encapsulated, _, rfl⟩ := supported
      simp only [Creates, ite_false, Nat.add_zero]
    · simpa only [Creates, RegistrationNativeSecretWordKemEarlyKeys.Creates, ite_false, Nat.add_zero] using
        (RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.step_length setup selected pairs publicKey challenge _ before.1.2.1 actual supported)
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map] at called
    obtain ⟨actual, _, rfl⟩ := called
    simp only [Creates, ite_false, Nat.add_zero]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      StateT.run, pure_apply, map_pure, mem_support_pure_iff] at called
    cases called
    simp only [Creates, ite_false, Nat.add_zero]

private theorem bounded_size {J StateTgt Value : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT StateTgt ProbComp)) (size : StateTgt → Nat)
    (predicate : spec.Domain → Prop) [DecidablePred predicate]
    (step : ∀ query before result, result ∈ support ((implementation query).run before) →
      size result.2 ≤ size before + (if predicate query then 1 else 0))
    (work : OracleComp spec Value) (cap : Nat) (bounded : work.IsQueryBoundP predicate cap)
    (before : StateTgt) (result : Value × StateTgt)
    (called : result ∈ support ((simulateQ implementation work).run before)) :
    size result.2 ≤ size before + cap := by
  induction work using OracleComp.inductionOn generalizing cap before result with
  | pure value =>
    cases (mem_support_pure_iff _ _).mp called
    exact Nat.le_add_right _ _
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨middle, reached, continued⟩ := called
    have growth := step query before middle reached
    have later := ih middle.1 _ (bounded.2 middle.1) middle.2 result continued
    split_ifs at growth later with creates
    · have positive := bounded.1.resolve_left (not_not.mpr creates)
      omega
    · omega

/-- Actual adaptive receipt-instrumented Word execution stays within its source creation cap, including arbitrary prior receipts. -/
theorem retained_length {Value : Type} (exposed : Bool) (work : OracleComp WordSpec Value)
    (cap : Nat) (bounded : work.IsQueryBoundP (Creates (KemSK := KemSK)) cap)
    (before : State × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (result : Value × (State × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed)) work).run before)) :
    result.2.1.1.2.1.1.keys.length ≤ before.1.1.2.1.1.keys.length + cap :=
  bounded_size _ (fun current : State × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State => current.1.1.2.1.1.keys.length)
    (Creates (KemSK := KemSK))
    (fun query before result called => Nat.le_of_eq (step_length setup ambient selected pairs publicKey challenge candidate root exposed query before.1 _
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported _ query before result called).1))
    work cap bounded before result called

/-- Each actual indexed callback keeps the source birth bill in its own selected exposure mode. -/
theorem indexed_step (checks : PqxdhServerAuthExperiment.Checks)
    (exposure : (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).Domain → Bool)
    (query : (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (before : State × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).Range query ×
      (State × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (called : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root (exposure query)))
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)).run before)) :
    result.2.1.1.2.1.1.keys.length ≤ before.1.1.2.1.1.keys.length +
      (if RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.Active .create query then 1 else 0) :=
  retained_length setup ambient selected pairs publicKey challenge candidate root (exposure query) _ _
    (RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.word_bound setup checks query) before result called

/-- The actual complete adaptive indexed/receipt interpreter inherits its original constructor cap under per-query exposure. -/
theorem indexed_length {Value : Type} (checks : PqxdhServerAuthExperiment.Checks)
    (exposure : (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).Domain → Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.Active (n := n) (source := source) (KemSK := KemSK) .create) cap)
    (before : State × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (result : Value × (State × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (called : result ∈ support ((simulateQ (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root (exposure query)))
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)) work).run before)) :
    result.2.1.1.2.1.1.keys.length ≤ before.1.1.2.1.1.keys.length + cap :=
  bounded_size _ (fun current : State × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State => current.1.1.2.1.1.keys.length)
    (RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.Active .create)
    (indexed_step setup ambient selected pairs publicKey challenge candidate root checks exposure) work cap bounded before result called

/-- The original public budget bounds the reached private pool of the literal stopped live client, with complete receipts/root/cache state retained. -/
theorem template_length {Value : Type} (checks : PqxdhServerAuthExperiment.Checks)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (publication : RegistrationNativeExperiment.Public) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value) (qRead : Nat)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication))
    (exposure : (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).Domain → Bool)
    (before : State × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (result : Bool × (State × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (called : result ∈ support ((simulateQ (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root (exposure query)))
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query))
      (RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate (n := n) setup.source budget filter guess target winning
        created credential publication bounds adversary)).run before)) :
    result.2.1.1.2.1.1.keys.length ≤ before.1.1.2.1.1.keys.length + budget.create :=
  indexed_length setup ambient selected pairs publicKey challenge candidate root checks exposure _ _
    (RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_bills (n := n) setup.source budget filter guess target winning
      created credential publication bounds adversary qRead bounded).1 before result called

/-- A reached affordable Word-model creation consumes the literal next reserved pair with no native/root/cache changes or fallback sampler. -/
theorem create_reserved (exposed : Bool) (before : State) (room : before.1.2.1.1.keys.length < pairs.length) :
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed
      (.inr (.inl (.inl (.inr (.inl .create)))))).run before =
    pure ((RegistrationNativeSecretWordKemPool.created before.1.2.1.1 pairs[before.1.2.1.1.keys.length]).1,
      ((before.1.1, (((RegistrationNativeSecretWordKemPool.created before.1.2.1.1 pairs[before.1.2.1.1.keys.length]).2,
        before.1.2.1.2), before.1.2.2)), before.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
    StateT.run, RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace]
  convert congrArg (Functor.map (fun reached : (Nat × MlKem768PublicKey) × RegistrationNativeSecretWordKemProvider.State KemSK =>
      (reached.1, ((before.1.1, (reached.2, before.1.2.2)), before.2))))
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.create_reserved setup selected pairs publicKey challenge before.1.2.1 room) using 1
  all_goals simp only [StateT.run, Functor.map_map, map_pure]
  congr 1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.step_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.step_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.retained_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.retained_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.indexed_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.indexed_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.indexed_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.indexed_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.template_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.template_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.create_reserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.create_reserved

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.step_length includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.pool_length,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.step_length]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.retained_length includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.bounded_size,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.step_length,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.indexed_step includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.retained_length,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.word_bound]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.indexed_length includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.bounded_size,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.indexed_step]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.template_length includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.indexed_length,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_bills]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCapacity.create_reserved includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.create_reserved]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step]
