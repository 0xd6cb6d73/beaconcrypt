-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly
/-! The actual Word mode provider keeps unexposed genuine encapsulation and the single exposed discard separate, while prepared creations avoid keygen fallback. Generic cost inputs here are transport parameters, not endpoint premises. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient (LocalSpec)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
/-- Per-query source fee, preserving native primitive calls and genuine getters while reserved births cost zero. -/
def localCost (ambientCost : (Ambient (n := n) (source := source) (E := E)).Domain → Nat) (qEncap : Nat) :
    (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Nat
  | .inl query => ambientCost query
  | .inr (.inl query) => ambientCost (.inl (.primitive query))
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => qEncap
private theorem pool_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (query : PqxdhLiveKemBirth.Query)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (room : query = .create → before.2.1.1.keys.length < pairs.length)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed
      (.inr (.inr (.inl query)))).run before).IsTotalQueryBound 0 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary, StateT.run,
    IsTotalQueryBound, isQueryBound_map_iff]
  cases query <;> simp only [RegistrationNativeSecretWordKemEarly.early,
    RegistrationNativeSecretWordKemProvider.ordinary, RegistrationNativeSecretWordKemProvider.pool,
    StateT.run, isQueryBound_map_iff]
  case create =>
    simp only [List.getElem?_eq_some_iff.mpr ⟨room rfl, rfl⟩]
    trivial
  case reveal handle => trivial
  case decapsulate handle ciphertext =>
    cases before.2.1.1.keys[handle]? <;> simp [functional.exact]
    split <;> trivial
private def getter : (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Bool
  | .inr (.inr (.inr _)) => true
  | _ => false
/-- Actual native leaves retain their individual source bills; affordable pool leaves are free and an exposed first getter retains its discard. -/
theorem query_draws (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (ambientCost : (Ambient (n := n) (source := source) (E := E)).Domain → Nat)
    (ambientBound : ∀ query state, ((ambient query).run state).IsTotalQueryBound (ambientCost query))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (room : query = .inr (.inr (.inl .create)) → before.2.1.1.keys.length < pairs.length)
    (qEncap : Nat)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed query).run before).IsTotalQueryBound
      (localCost (KemSK := KemSK) ambientCost qEncap query + if exposed && getter query then (if before.2.1.2.isNone then 32 else 0) else 0) := by
  rcases query with native | (other | (pool | key))
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff, localCost, getter, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero] using ambientBound native before.1
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff, localCost, getter, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ite_false, Nat.add_zero] using ambientBound (.inl (.primitive other)) before.1
  · simpa only [localCost, getter, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_add] using
      pool_zero setup ambient selected pairs publicKey challenge exposed pool before (fun same => room (by rw [same])) functional
  · refine (RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.mode_encapsulation_draws setup ambient
      selected pairs publicKey key challenge exposed before qEncap encapBound).mono ?_
    simp only [localCost, getter, Bool.and_true]
    cases exposed <;> simp
    split_ifs <;> omega

private theorem phase_step (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (result : (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed query).run before)) :
    result.2.2.1.2.isNone = if exposed && getter query then false else before.2.1.2.isNone := by
  rcases query with native | (other | (pool | key))
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run, support_map] at called
    obtain ⟨actual, _, rfl⟩ := called
    simp [getter]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run, support_map] at called
    obtain ⟨actual, _, rfl⟩ := called
    simp [getter]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary, StateT.run, support_map] at called
    obtain ⟨actual, supported, rfl⟩ := called
    simpa only [getter, Bool.and_false, Bool.false_eq_true, ite_false] using
      congrArg Option.isNone (RegistrationNativeSecretWordKemEarlyKeys.nonexposed_phase setup.baseImpl setup.kem
        selected pairs publicKey challenge (.inr (.inl pool)) (by simp [RegistrationNativeKemRouting.IsExposed]) before.2.1 actual supported)
  · cases exposed <;> simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary, StateT.run,
      StateT.lift, Bool.false_eq_true, ite_false, ite_true, bind_pure_comp, Functor.map_map, support_map] at called
    all_goals obtain ⟨actual, supported, rfl⟩ := called
    · rfl
    · have marked := RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider.early_getter setup.baseImpl setup.kem
        selected pairs publicKey key challenge before.2.1 actual supported
      cases phase : actual.2.2 <;> simp_all [getter]

def Creates : (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inr (.inr (.inl .create)) => True
  | _ => False
instance createsDecidable : DecidablePred (Creates (n := n) (source := source) (E := E) (KemSK := KemSK)) := fun query => by
  unfold Creates
  split <;> infer_instance
private theorem step_length (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (result : (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed query).run before)) :
    result.2.2.1.1.keys.length = before.2.1.1.keys.length + if Creates (KemSK := KemSK) query then 1 else 0 := by
  rcases query with native | (other | (pool | key))
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run, support_map] at called
    obtain ⟨actual, _, rfl⟩ := called
    simp [Creates]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run, support_map] at called
    obtain ⟨actual, _, rfl⟩ := called
    simp [Creates]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary, StateT.run, support_map] at called
    obtain ⟨actual, supported, rfl⟩ := called
    cases pool <;> simpa only [Creates, RegistrationNativeSecretWordKemEarlyKeys.Creates, ite_true, ite_false] using
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.step_length setup selected pairs publicKey challenge _ before.2.1 actual supported)
  · cases exposed <;> simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary, StateT.run,
      StateT.lift, Bool.false_eq_true, ite_false, ite_true, bind_pure_comp, Functor.map_map, support_map] at called
    all_goals obtain ⟨actual, supported, rfl⟩ := called
    · simp [Creates]
    · simpa only [Creates, RegistrationNativeSecretWordKemEarlyKeys.Creates, ite_false] using
        (RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.step_length setup selected pairs publicKey challenge _ before.2.1 actual supported)

/-- Adaptive actual mode execution pays its primitive fee ledger plus one remaining discard. Structural counts and room are intended for internal source instantiation. -/
theorem program_draws (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (ambientCost : (Ambient (n := n) (source := source) (E := E)).Domain → Nat)
    (ambientBound : ∀ query state, ((ambient query).run state).IsTotalQueryBound (ambientCost query))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (qEncap : Nat)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (work : OracleComp (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (count cap : Nat) (createdBound : work.IsQueryBoundP (Creates (KemSK := KemSK)) count)
    (bounded : PqxdhRecordLiftCtxProgramBounds.Weighted (localCost (KemSK := KemSK) ambientCost qEncap) work cap)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (room : before.2.1.1.keys.length + count ≤ pairs.length) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed) work).run before).IsTotalQueryBound
      (cap + if before.2.1.2.isNone then 32 else 0) := by
  induction work using OracleComp.inductionOn generalizing count cap before with
  | pure value => trivial
  | query_bind query next ih =>
    rw [PqxdhRecordLiftCtxProgramBounds.Weighted, isQueryBound_query_bind_iff] at bounded
    rw [isQueryBoundP_query_bind_iff] at createdBound
    have affordable : query = .inr (.inr (.inl .create)) → before.2.1.1.keys.length < pairs.length := by
      intro same
      have positive := createdBound.1.resolve_left (by simp [same, Creates])
      omega
    simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query,
      OracleQuery.cont_query, id_eq, monadLift_self]
    refine (isTotalQueryBound_bind_of_mem_support
      (prefixBound := localCost (KemSK := KemSK) ambientCost qEncap query + if exposed && getter query then (if before.2.1.2.isNone then 32 else 0) else 0)
      (suffixBound := cap - localCost (KemSK := KemSK) ambientCost qEncap query + if exposed && getter query then 0 else (if before.2.1.2.isNone then 32 else 0))
      (query_draws setup ambient ambientCost ambientBound selected pairs publicKey challenge exposed query before affordable qEncap encapBound functional)
      (fun reached called => ?_)).mono ?_
    · have growth := step_length setup ambient selected pairs publicKey challenge exposed query before reached called
      have tailRoom : reached.2.2.1.1.keys.length + (if Creates (KemSK := KemSK) query then count - 1 else count) ≤ pairs.length := by
        split_ifs at growth ⊢ with creates
        · have positive := createdBound.1.resolve_left (not_not.mpr creates)
          omega
        · omega
      have phase := phase_step setup ambient selected pairs publicKey challenge exposed query before reached called
      have later := ih reached.1 _ _ (createdBound.2 reached.1) (bounded.2 reached.1) reached.2 tailRoom
      by_cases active : (exposed && getter query) = true <;>
        simpa only [phase, active, ite_true, ite_false, Bool.false_eq_true] using later
    · split_ifs <;> omega

/-- Universal source classification of the actual reserved-pool birth leaf. -/
theorem creates_iff (query : (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) :
    Creates (KemSK := KemSK) query ↔ query = .inr (.inr (.inl .create)) := by
  unfold Creates
  split <;> simp_all

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.localCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.localCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.query_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.query_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.Creates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.Creates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.createsDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.createsDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.program_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.program_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.creates_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.creates_iff

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.program_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.query_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.phase_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.step_length,
  OracleComp.isTotalQueryBound_bind_of_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.query_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.pool_zero,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.mode_encapsulation_draws]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.phase_step includes [
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarlyKeys.nonexposed_phase,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider.early_getter]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.step_length includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.step_length]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
  BeaconcryptCore.Computational.PqxdhInitializerSecrecy.kemAmbientImpl]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarly.early]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeSecretWordKemProvider.pool includes [
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemPool.created,
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemPool.record,
  BeaconcryptCore.Computational.PqxdhInitializerSecrecy.kemAmbientImpl]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarly.early includes [
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemProvider.ordinary]
