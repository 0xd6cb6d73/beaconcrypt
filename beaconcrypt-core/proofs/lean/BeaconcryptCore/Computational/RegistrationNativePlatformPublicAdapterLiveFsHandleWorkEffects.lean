-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkRead

/-! Full-state counting transport for the original live World and native callbacks. The transport keeps every reply and reached state; actual sampler bounds are supplied internally at the concrete leaves. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhRecordLiftInterface
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value Other : Type}

/-- Forwarding each original coin preserves its query count and the complete returned value. -/
theorem coins_cost (work : ProbComp Value) (cap : Nat) (bounded : work.IsTotalQueryBound cap) :
    (simulateQ coins work).IsTotalQueryBound cap := by
  exact bounded.simulateQ_of_step (fun query => by
    simp [coins, IsTotalQueryBound, isQueryBound_query_iff])

/-- Original counter annotation and World publication retain the same sampling allowance. -/
theorem sampled_cost (work : ProbComp Value) (cap : Nat) (bounded : work.IsTotalQueryBound cap)
    (before : WorldH n) : ((sampledH work).run before).IsTotalQueryBound cap := by
  have counted : ((simulateQ PqxdhRecordLiftWorld.countCoin work).run before.primitive.1.uniform).IsTotalQueryBound cap := by
    rw [← PqxdhRecordLiftWorld.countCoin_forget work before.primitive.1.uniform] at bounded
    simpa only [IsTotalQueryBound, isQueryBound_map_iff] using bounded
  simpa only [sampledH, StateT.run, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using
    coins_cost _ cap counted

/-- Native publication retains every actual query and every nonlocal state coordinate. -/
theorem native_work_cost
    (work : StateT (NativeH n source P) (OracleComp (CellService.Spec + unifSpec)) Value)
    (cap : Nat) (bounded : ∀ state, (work.run state).IsTotalQueryBound cap)
    (before : StateH n source P KemSK) : ((nativeWorkH work).run before).IsTotalQueryBound cap := by
  simpa only [nativeWorkH, StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using bounded before.1.1

/-- The original World lens publishes the returned World over the reached native state. -/
theorem world_work_cost
    (work : StateT (WorldH n) (OracleComp (CellService.Spec + unifSpec)) Value)
    (cap : Nat) (bounded : ∀ state, (work.run state).IsTotalQueryBound cap)
    (before : StateH n source P KemSK) : ((worldWorkH work).run before).IsTotalQueryBound cap := by
  apply native_work_cost _ cap _ before
  intro state
  simpa only [StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using bounded state.server.world.world

/-- The actual platform callback keeps its returned platform state and all original coins. -/
theorem platform_work_cost (work : StateT P ProbComp Value) (cap : Nat)
    (bounded : ∀ state, (work.run state).IsTotalQueryBound cap) (before : StateH n source P KemSK) :
    ((platformWorkH work).run before).IsTotalQueryBound cap := by
  apply native_work_cost _ cap _ before
  intro state
  simpa only [StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using
    coins_cost (work.run state.platform) cap (bounded _)

/-- The genuine final uniform-counter mask adds no query and preserves the full returned state. -/
theorem finish_native_cost (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (cap : Nat) (bounded : ∀ state, (work.run state).IsTotalQueryBound cap)
    (before : StateH n source P KemSK) : ((finishNativeH work).run before).IsTotalQueryBound cap := by
  simpa only [finishNativeH, StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using bounded before

/-- Every full-state bind uses the actual reached state in its continuation allowance. -/
theorem hm_bind_cost (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (next : Value → HM (n := n) (source := source) (P := P) (KemSK := KemSK) Other)
    (first second : Nat) (bounded : ∀ state, (work.run state).IsTotalQueryBound first)
    (nextBound : ∀ value state, ((next value).run state).IsTotalQueryBound second)
    (before : StateH n source P KemSK) : ((work >>= next).run before).IsTotalQueryBound (first + second) := by
  change (work.run before >>= fun result => (next result.1).run result.2).IsTotalQueryBound (first + second)
  exact isTotalQueryBound_bind (bounded before) (fun result => nextBound result.1 result.2)

/-- A real shared-ROM hash has its original64-coin miss allowance, at every cache state. -/
theorem hash_capability_cost (bytes : List UInt8) (before : WorldH n) :
    ((capabilityH (.hash bytes)).run before).IsTotalQueryBound 64 := by
  simpa only [capabilityH, StateT.run, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using
    sampled_cost _ 64 (CtxComputationalSecurity.ctxRandomOracle_total_query_bound ((), bytes) before.primitive.2) before

/-- Every original persistent legacy seed lookup retains its real64-byte miss sampler. -/
theorem legacy_seed_cost (slot : Slot n)
    (before : PqxdhRecordLiftLazyTable.State (PqxdhRecordLiftWorld.SeedSpec n)) :
    ((PqxdhRecordLiftLazyTable.impl slot).run before).IsTotalQueryBound 64 := by
  cases found : before.1 slot with
  | none =>
    rw [PqxdhRecordLiftLazyTable.run_miss slot before found]
    simpa only [IsTotalQueryBound, isQueryBound_map_iff] using PqxdhRecordLiftSeedCut.seed_bound
  | some seed =>
    rw [PqxdhRecordLiftLazyTable.run_hit slot before seed found]
    trivial

/-- Resolving any legacy reference has a uniform64-coin allowance, including every absent cache. -/
theorem resolve_cost (role : Role) (reference : KernelRef n) (before : WorldH n) :
    ((resolveH role reference).run before).IsTotalQueryBound 64 := by
  cases reference with
  | known current => trivial
  | hidden slot =>
    simpa only [resolveH, StateT.run, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using
      sampled_cost _ 64 (legacy_seed_cost slot before.seeds) before

/-- A physical capability query has a uniform64 allowance without an owner or phase promise. -/
theorem capability_cost (query : (CapabilitySpec n).Domain) (before : WorldH n) :
    ((capabilityH query).run before).IsTotalQueryBound 64 := by
  cases query with
  | peerPresent keyId => trivial
  | ownerPresent owner => trivial
  | appendOwner identity scalar phase => trivial
  | advanceOwner owner phase =>
    simp only [capabilityH, StateT.run]
    split
    · split <;> trivial
    · trivial
  | installServer keyId binding reference =>
    simp only [capabilityH, installServerRefH, StateT.run]
    split
    · trivial
    · split
      · simpa only [bind_pure_comp, StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using
          resolve_cost .server reference before
      · trivial
  | installBeacon owner shell reference =>
    simp only [capabilityH, installBeaconRefH, StateT.run]
    split
    · simpa only [bind_pure_comp, StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using
        resolve_cost .beacon reference before
    · trivial
  | hash bytes => exact hash_capability_cost bytes before

/-- Original precharging adds no query; coin and capability requests retain their actual callbacks. -/
theorem effects_cost (query : (EnvEffects n).Domain) (before : WorldH n) :
    ((effectsH query).run before).IsTotalQueryBound 64 := by
  cases query with
  | inl coin =>
    exact (sampled_cost (unifSpec.query coin : ProbComp _) 1
      (by simp [IsTotalQueryBound, isQueryBound_query_iff])
      (chargeKindH (effectKind (.inl coin)) before)).mono (by decide)
  | inr request => exact capability_cost request (chargeKindH (effectKind (.inr request)) before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.coins_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.coins_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.sampled_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.sampled_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.native_work_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.native_work_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.world_work_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.world_work_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.platform_work_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.platform_work_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_native_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_native_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.hm_bind_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.hm_bind_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.hash_capability_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.hash_capability_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.legacy_seed_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.legacy_seed_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.resolve_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.resolve_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.capability_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.capability_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.effects_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.effects_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.sampled_cost includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.countCoin_forget]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.platform_work_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.coins_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.hash_capability_cost includes [
  BeaconcryptCore.Computational.CtxComputationalSecurity.ctxRandomOracle_total_query_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.legacy_seed_cost includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftSeedCut.seed_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.effects_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.capability_cost]
