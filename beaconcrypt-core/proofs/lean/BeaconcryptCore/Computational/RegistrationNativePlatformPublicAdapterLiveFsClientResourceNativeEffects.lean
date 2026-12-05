-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhRecordLiftSeedCut
import BeaconcryptCore.Computational.CtxComputationalSecurity
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Actual World primitive draw fees retain shared hash and initial-seed caches. These native fees are separate from virtual message-cell comparison draws. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects
open PqxdhRecordLiftInterface PqxdhRecordLiftWorld
variable {n : Nat} {Value : Type}
/-- Actual counter instrumentation preserves the sampler's complete uniform-query bound. -/
theorem sampled_bound (work : ProbComp Value) (cap : Nat) (bounded : work.IsTotalQueryBound cap) (before : State n) :
    ((sampled work).run before).IsTotalQueryBound cap := by
  rw [← countCoin_forget work before.primitive.1.uniform] at bounded
  simpa only [sampled, StateT.run, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using bounded
/-- Source-known kernels need no sampling; a missing hidden entry retains both directional32-byte halves. -/
def seedCost : KernelRef n → Nat
  | .known _ => 0
  | .hidden _ => 64
/-- Actual resolution preserves its cache/update semantics and costs at most one complete initial seed. -/
theorem resolve_draws (role : Role) (reference : KernelRef n) (before : State n) :
    ((resolve role reference).run before).IsTotalQueryBound (seedCost reference) := by
  cases reference with
  | known known => trivial
  | hidden slot =>
    cases found : before.seeds.1 slot with
    | none =>
      rw [PqxdhRecordLiftWorldBudget.resolve_miss_count role slot before found]
      simpa only [seedCost, IsTotalQueryBound, isQueryBound_map_iff] using PqxdhRecordLiftSeedCut.seed_bound
    | some seed =>
      rw [resolve_hit role slot before seed found]
      trivial

private theorem installServer_draws (key : Std.U64) (identity : PeerBinding) (reference : KernelRef n) (before : State n) :
    ((installServer key identity reference).run before).IsTotalQueryBound (seedCost reference) := by
  simp only [installServer, StateT.run]
  cases found : before.server with
  | none => trivial
  | some server =>
    dsimp only
    split
    · simpa only [bind_pure_comp, StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using resolve_draws .server reference before
    · trivial

private theorem installBeacon_draws (owner : Nat) (shell : BeaconShell) (reference : KernelRef n) (before : State n) :
    ((installBeacon owner shell reference).run before).IsTotalQueryBound (seedCost reference) := by
  simp only [installBeacon, StateT.run]
  split
  · simpa only [bind_pure_comp, StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using resolve_draws .beacon reference before
  · trivial

/-- Actual capability sampler fees distinguish hidden seed resolution and the shared64-byte hash cache. -/
def capabilityCost : (CapabilitySpec n).Domain → Nat
  | .installServer _ _ reference | .installBeacon _ _ reference => seedCost reference
  | .hash _ => 64
  | _ => 0
/-- Complete capability callbacks retain all failures, optional cache hits and actual poststates. -/
theorem capability_draws (query : (CapabilitySpec n).Domain) (before : State n) :
    ((capability query).run before).IsTotalQueryBound (capabilityCost query) := by
  cases query with
  | peerPresent key | ownerPresent owner | appendOwner pin key phase => trivial
  | advanceOwner owner phase =>
    simp only [capability, StateT.run, capabilityCost]
    split <;> first | trivial | (split <;> trivial)
  | installServer key identity reference => exact installServer_draws key identity reference before
  | installBeacon owner shell reference => exact installBeacon_draws owner shell reference before
  | hash bytes =>
    simpa only [capability, StateT.run, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff, capabilityCost] using
      sampled_bound _ 64 (CtxComputationalSecurity.ctxRandomOracle_total_query_bound ((), bytes) before.primitive.2) before

/-- Each literal direct coin has one query; capability requests use their actual cache/seed fee. -/
def effectCost : (EnvEffects n).Domain → Nat
  | .inl _ => 1
  | .inr query => capabilityCost query
/-- The actual World effect handler retains both its uniform/effect counts and complete backend. -/
theorem effects_draws (query : (EnvEffects n).Domain) (before : State n) :
    ((effects query).run before).IsTotalQueryBound (effectCost query) := by
  cases query with
  | inl coin =>
    simpa only [effects, StateT.run, effectCost] using
      sampled_bound (unifSpec.query coin : ProbComp _) 1
        (by simp [IsTotalQueryBound, isQueryBound_query_iff]) (chargeEffect (.inl coin) before)
  | inr request =>
    simpa only [effects, StateT.run, effectCost] using capability_draws request (chargeEffect (.inr request) before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.sampled_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.sampled_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.seedCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.seedCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.resolve_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.resolve_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capability_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capability_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effects_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effects_draws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.sampled_bound includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.countCoin_forget]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.resolve_draws includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorldBudget.resolve_miss_count,
  BeaconcryptCore.Computational.PqxdhRecordLiftSeedCut.seed_bound,
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.resolve_hit]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capability_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.installServer_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.installBeacon_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.sampled_bound,
  BeaconcryptCore.Computational.CtxComputationalSecurity.ctxRandomOracle_total_query_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effects_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capability_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.sampled_bound]

#guard_full_output_values BeaconcryptCore.Computational.PqxdhRecordLiftWorld.sampled includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.countCoin]

#guard_full_output_values BeaconcryptCore.Computational.PqxdhRecordLiftWorld.capability includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.installServer,
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.installBeacon,
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.sampled,
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle]

#guard_full_output_values BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.sampled,
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.capability,
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.chargeEffect]

#guard_full_output_values BeaconcryptCore.Computational.PqxdhRecordLiftWorld.resolve includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.sampled,
  BeaconcryptCore.Computational.PqxdhRecordLiftLazyTable.impl]

#guard_full_output_values BeaconcryptCore.Computational.PqxdhRecordLiftWorld.installServer includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.resolve,
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.markUsed]

#guard_full_output_values BeaconcryptCore.Computational.PqxdhRecordLiftWorld.installBeacon includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.resolve,
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.markUsed]
