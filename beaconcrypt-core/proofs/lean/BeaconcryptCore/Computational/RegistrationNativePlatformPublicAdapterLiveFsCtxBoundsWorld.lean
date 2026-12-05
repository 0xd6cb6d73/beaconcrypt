-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsAlgebra
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentNativeMask

/-! Actual World operations retain their complete changing states and post-callback masks. Only the literal public-hash branch contributes a CTX resource here; original probabilistic, platform and cell work contributes none. These are all-entering-state syntax bounds, with no source, reachability or callback-budget premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhRecordLiftInterface
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

/-- Exactly the original public-hash World operation, before its actual charge. -/
def worldHash : (EnvEffects n).Domain → Prop
  | .inr (.hash _) => True
  | _ => False

instance worldHashDecidable : DecidablePred (worldHash (n := n)) := fun query => by
  rcases query with coin | request
  · exact isFalse id
  · cases request <;> dsimp only [worldHash] <;> infer_instance

/-- Original coins retain the same adaptive computation and consume no CTX class. -/
theorem coins_service_bound (kind : QueryClass) (work : ProbComp A) :
    (simulateQ ctxQueries (simulateQ Known.coin work)).IsQueryBoundP (servicePredicate kind) 0 := by
  apply RawCtxSourceOpen.simulate_bound ctxQueries (knownPredicate kind) (servicePredicate kind) _ 0
    (coins_known_bound kind work)
  intro query
  simp only [ctxQueries, isQueryBoundP_query_iff, servicePredicate]
  intro counted
  simp only [counted, ite_true, Nat.zero_lt_succ]

/-- Cell and original coin queries have zero hash, seal and raw-opening cost. -/
theorem cells_service_bound (kind : QueryClass) (work : OracleComp (Spec + unifSpec) A) :
    (simulateQ cellQueries work).IsQueryBoundP (servicePredicate kind) 0 := by
  apply RawCtxSourceOpen.simulate_bound cellQueries (fun _ => False) (servicePredicate kind) work 0
    (isQueryBoundP_false _ 0)
  intro query
  cases query with
  | inl query => simp [cellQueries, isQueryBoundP_query_iff, servicePredicate]
  | inr query => exact coins_service_bound kind (unifSpec.query query)

/-- Forwarding an arbitrary literal CTX program preserves its exact counted class. -/
theorem ctx_service_bound (kind : QueryClass) (work : OracleComp Known.Spec A) (count : Nat)
    (bounded : work.IsQueryBoundP (knownPredicate kind) count) :
    (simulateQ ctxQueries work).IsQueryBoundP (servicePredicate kind) count := by
  apply RawCtxSourceOpen.simulate_bound ctxQueries (knownPredicate kind) (servicePredicate kind) work count bounded
  intro query
  simp only [ctxQueries, isQueryBoundP_query_iff, servicePredicate]
  intro counted
  simp only [counted, ite_true, Nat.zero_lt_succ]

/-- The actual counted World sampler keeps its complete result and count update. -/
theorem sampled_service_bound (kind : QueryClass) (work : ProbComp A) (before : RecordState n) :
    ((sampled work).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  simpa only [sampled, StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using
    coins_service_bound kind ((simulateQ PqxdhRecordLiftWorld.countCoin work).run 0)

private theorem resolve_class (kind : QueryClass) (role : Role) (ref : KernelRef n) (before : RecordState n) :
    ((resolve role ref).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  cases ref with
  | known current => simp [resolve, StateT.run_pure]
  | hidden slot =>
      simpa only [resolve, StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using
        sampled_service_bound kind ((PqxdhRecordLiftLazyTable.impl slot).run before.seeds) before

private theorem capability_class (kind : QueryClass) (query : (CapabilitySpec n).Domain) (before : RecordState n) :
    ((capability query).run before).IsQueryBoundP (servicePredicate kind)
      (match kind, query with | .hash, .hash _ => 1 | _, _ => 0) := by
  cases query with
  | peerPresent key => simp [capability, StateT.run]
  | ownerPresent owner => simp [capability, StateT.run]
  | appendOwner identifier binding phase => simp [capability, StateT.run]
  | advanceOwner owner phase =>
      cases found : before.owners[owner]? with
      | none => simp [capability, StateT.run, found]
      | some previous => cases previous with
        | inactive old => simp only [capability, StateT.run, found]; split <;> trivial
        | established shell kernel => simp [capability, StateT.run, found]
  | installServer key binding ref =>
      cases found : before.server with
      | none => simp [capability, installServerRef, StateT.run, found]
      | some server =>
          simp only [capability, installServerRef, StateT.run, found]
          split
          · simpa only [StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using resolve_class kind .server ref before
          · trivial
  | installBeacon owner shell ref =>
      simp only [capability, installBeaconRef, StateT.run]
      split
      · simpa only [StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using resolve_class kind .beacon ref before
      · trivial
  | hash bytes =>
      simp only [capability, publicHash, StateT.run, bind_pure_comp, isQueryBoundP_map_iff]
      apply ctx_service_bound
      cases kind <;> rw [Known.hash, isQueryBoundP_query_iff]
      · intro _counted; exact Nat.zero_lt_succ 0
      · intro counted; change False at counted; contradiction
      · intro counted; change False at counted; contradiction

/-- Each actual charged World effect has cost one only for its public hash. -/
theorem effects_class_bound (kind : QueryClass) (query : (EnvEffects n).Domain) (before : RecordState n) :
    ((effects query).run before).IsQueryBoundP (servicePredicate kind)
      (if worldHash query then (match kind with | .hash => 1 | _ => 0) else 0) := by
  cases query with
  | inl coin =>
      rw [ite_eq_right (show ¬ worldHash (n := n) (.inl coin) from id)]
      simpa only [effects, StateT.run, EnvEffects, OracleSpec.Range, OracleSpec.add_apply_inl] using
        sampled_service_bound kind (unifSpec.query coin) (chargeKind (effectKind (n := n) (.inl coin)) before)
  | inr request =>
      have result := capability_class kind request (chargeKind (effectKind (n := n) (.inr request)) before)
      cases request <;> cases kind <;> simpa only [effects, StateT.run, worldHash, ite_true, ite_false] using result

/-- Actual native-lens state publication preserves any already established syntax bound. -/
theorem native_work_class_bound (kind : QueryClass)
    (work : StateT (Native n source P) (OracleComp ServiceSpec) A) (count : Nat)
    (bounded : ∀ before, (work.run before).IsQueryBoundP (servicePredicate kind) count)
    (before : State n source P KemSK) :
    ((nativeWork work).run before).IsQueryBoundP (servicePredicate kind) count := by
  simpa only [nativeWork, StateT.run, isQueryBoundP_map_iff] using bounded before.1.1

/-- Actual platform effects retain all original poststates while adding no CTX query. -/
theorem platform_class_bound (kind : QueryClass) (work : StateT P ProbComp A)
    (before : State n source P KemSK) :
    ((platformWork work).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  simpa only [platformWork, nativeWork, StateT.run, isQueryBoundP_map_iff] using
    coins_service_bound kind (work.run before.1.1.platform)

/-- The original current-only post-callback mask preserves the actual resource bound. -/
theorem finish_native_class_bound (kind : QueryClass) (work : ServiceM n source P KemSK A) (count : Nat)
    (before : State n source P KemSK)
    (bounded : (work.run before).IsQueryBoundP (servicePredicate kind) count) :
    ((Component.finishNative work).run before).IsQueryBoundP (servicePredicate kind) count := by
  simpa only [Component.finishNative, StateT.run, isQueryBoundP_map_iff] using bounded

/-- The literal World callback, with its original native mask, keeps the exact hash-only cost. -/
theorem world_class_bound (kind : QueryClass) (query : (EnvEffects n).Domain)
    (before : State n source P KemSK) :
    ((Component.World.maskedQueries query).run before).IsQueryBoundP (servicePredicate kind)
      (if worldHash query then (match kind with | .hash => 1 | _ => 0) else 0) := by
  apply finish_native_class_bound
  simpa only [Component.World.queries, world_work_run, isQueryBoundP_map_iff] using
    effects_class_bound kind query before.1.1.server.world.world

/-- Arbitrary adaptive World programs use only their original public-hash syntax cap. -/
theorem world_program_class_bound (kind : QueryClass) (work : OracleComp (EnvEffects n) A) (count : Nat)
    (bounded : work.IsQueryBoundP worldHash count) (before : State n source P KemSK) :
    ((simulateQ Component.World.maskedQueries work).run before).IsQueryBoundP (servicePredicate kind)
      (count * (match kind with | .hash => 1 | _ => 0)) :=
  state_class_bound worldHash (servicePredicate kind) Component.World.maskedQueries work count _ bounded
    (world_class_bound kind) before

/-- Publishing the actual reached record World changes no resource count. -/
theorem world_work_class_bound (kind : QueryClass)
    (work : StateT (RecordState n) (OracleComp ServiceSpec) A) (count : Nat)
    (bounded : ∀ before, (work.run before).IsQueryBoundP (servicePredicate kind) count)
    (before : State n source P KemSK) :
    ((worldWork work).run before).IsQueryBoundP (servicePredicate kind) count := by
  simpa only [world_work_run, isQueryBoundP_map_iff] using bounded before.1.1.server.world.world

/-- The actual counted native sampler retains its complete result and World. -/
theorem sampled_word_class_bound (kind : QueryClass) (work : ProbComp A) (before : State n source P KemSK) :
    ((sampledWord work).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  exact world_work_class_bound kind (sampled work) 0 (sampled_service_bound kind work) before

/-- A program with no selected seal has no submitted target plaintext, independently of its other requests. -/
theorem no_seals_plaintext_fits (work : OracleComp ServiceSpec A) (maximum : Nat)
    (bounded : work.IsQueryBoundP (servicePredicate .seal) 0) :
    work.AllQueriesSatisfy (fun query => servicePlaintextCost query ≤ maximum) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
      rw [isQueryBoundP_query_bind_iff] at bounded
      simp only [Nat.not_lt_zero, or_false, Nat.zero_sub, ite_self] at bounded
      rw [allQueriesSatisfy_query_bind_iff]
      refine ⟨?_, fun answer => ih answer (bounded.2 answer)⟩
      have notSeal : ¬ servicePredicate .seal query := bounded.1
      cases query with
      | inl cell => exact Nat.zero_le _
      | inr query =>
          rcases query with ((coin | (hash | input)) | raw) | known
          · exact Nat.zero_le _
          · exact Nat.zero_le _
          · change ¬ True at notSeal; exact False.elim (notSeal trivial)
          · exact Nat.zero_le _
          · exact Nat.zero_le _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.worldHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.worldHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.worldHashDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.worldHashDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.coins_service_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.coins_service_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cells_service_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cells_service_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_service_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ctx_service_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampled_service_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampled_service_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.effects_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.effects_class_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.native_work_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.native_work_class_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.platform_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.platform_class_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_native_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_native_class_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_class_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_program_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_program_class_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_class_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_native_class_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.effects_class_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_program_class_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.state_class_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_class_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.platform_class_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.coins_service_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_work_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_work_class_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampled_word_class_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampled_word_class_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.no_seals_plaintext_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.no_seals_plaintext_fits
