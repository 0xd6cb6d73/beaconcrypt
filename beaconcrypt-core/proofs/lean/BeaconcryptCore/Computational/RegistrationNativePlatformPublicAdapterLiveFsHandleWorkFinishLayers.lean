-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkBuild

/-! Actual Finish transports retain changing owners, Env and the complete ordered-observation/Word state. World-only syntax is restricted without dummy replies or additional queries. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService

open CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A B : Type}

/-- All three actual Finish state layers keep the same reached full tuple through bind. -/
theorem bm_bind_cost
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (next : A → BM (n := n) (source := source) (P := P) (KemSK := KemSK) B)
    (first second : Nat)
    (bounded : ∀ owners env before, (((work.run owners).run env).run before).IsTotalQueryBound first)
    (nextBound : ∀ value owners env before, ((((next value).run owners).run env).run before).IsTotalQueryBound second)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((work >>= next).run owners).run env).run before).IsTotalQueryBound (first + second) := by
  simp only [StateT.run_bind]
  exact isTotalQueryBound_bind (bounded owners env before)
    (fun result => nextBound result.1.1.1 result.1.1.2 result.1.2 result.2)

/-- Lifting persistent observed work retains both local states and its complete reached observation/Word pair. -/
theorem bm_base_cost
    (work : OM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (cap : Nat) (bounded : ∀ before, (work.run before).IsTotalQueryBound cap)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconBaseH work).run owners).run env).run before).IsTotalQueryBound cap := by
  simpa only [beaconBaseH, StateT.run_lift, StateT.run_bind, StateT.run_pure,
    bind_pure_comp, StateT.run_map, Functor.map_map, IsTotalQueryBound, isQueryBound_map_iff] using bounded before

/-- Actual World-only restriction retains the finite source allowance on every reply. -/
theorem world_restrict_cost
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A)
    (quiet : work.AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld (KemSK := KemSK)))
    (cap : Nat) (bounded : work.IsTotalQueryBound cap) :
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict work quiet).IsTotalQueryBound cap := by
  induction work using OracleComp.inductionOn generalizing cap with
  | pure value => trivial
  | query_bind query next ih =>
    have sourceBound := isTotalQueryBound_query_bind_iff.mp bounded
    cases query with
    | inl query =>
      change (liftM ((PqxdhRecordLiftInterface.EnvEffects n).query query) >>= fun reply =>
        RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict (next reply)
          (((allQueriesSatisfy_query_bind_iff _ _ _).mp quiet).2 reply) :
        OracleComp (PqxdhRecordLiftInterface.EnvEffects n) A).IsTotalQueryBound cap
      rw [isTotalQueryBound_query_bind_iff]
      exact ⟨sourceBound.1, fun reply => by
        apply ih reply
        exact sourceBound.2 reply⟩
    | inr query =>
      exact False.elim (((allQueriesSatisfy_query_bind_iff _ _ _).mp quiet).1)

/-- Adaptive actual Finish callbacks retain all changing state under the internally supplied query allowance. -/
theorem bm_program_cost {ι Value : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (BM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (work : OracleComp spec Value) (count stepCost : Nat) (bounded : work.IsTotalQueryBound count)
    (step : ∀ query owners env before, ((((impl query).run owners).run env).run before).IsTotalQueryBound stepCost)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((simulateQ impl work).run owners).run env).run before).IsTotalQueryBound (count * stepCost) := by
  induction work using OracleComp.inductionOn generalizing count owners env before with
  | pure value => trivial
  | query_bind query next ih =>
    have sourceBound := isTotalQueryBound_query_bind_iff.mp bounded
    simp only [simulateQ_bind, simulateQ_spec_query]
    apply (bm_bind_cost _ _ stepCost ((count - 1) * stepCost) (step query)
      (fun reply current environment reached => ih reply _ (sourceBound.2 reply) current environment reached)
      owners env before).mono
    have reduced : 1 + (count - 1) = count := by omega
    simpa only [Nat.add_mul, Nat.one_mul] using Nat.le_of_eq (congrArg (fun amount => amount * stepCost) reduced)

/-- The literal World-only frontend keeps the actual stateful effects and current-only mask. -/
theorem frontend_observed_cost
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (cap : Nat)
    (bounded : ∀ owners env, ((work.run owners).run env).IsTotalQueryBound cap)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((frontendObservedH work quiet).run owners).run env).run before).IsTotalQueryBound (cap * 64) := by
  unfold frontendObservedH
  exact state_program_cost _ _ cap 64
    (world_restrict_cost _ (quiet owners env) cap (bounded owners env))
    (fun query current => lift_observed_cost _ 64
      (fun state => finish_native_cost _ 64
        (fun reached => world_work_cost _ 64 (fun world => effects_cost query world) reached) state) current) before

/-- Persistent observation/state bind retains the original complete reached pair. -/
theorem om_bind_cost
    (work : OM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (next : A → OM (n := n) (source := source) (P := P) (KemSK := KemSK) B)
    (first second : Nat) (bounded : ∀ before, (work.run before).IsTotalQueryBound first)
    (nextBound : ∀ value before, ((next value).run before).IsTotalQueryBound second)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((work >>= next).run before).IsTotalQueryBound (first + second) := by
  exact isTotalQueryBound_bind (bounded before) (fun result => nextBound result.1 result.2)

/-- The real outer Finish merge publishes returned owners/Env over the SAME reached complete Word. -/
theorem beacon_observed_work_cost
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (cap : Nat)
    (bounded : ∀ owners env before, (((work.run owners).run env).run before).IsTotalQueryBound cap)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((beaconObservedWorkH work).run before).IsTotalQueryBound cap := by
  unfold beaconObservedWorkH
  apply (om_bind_cost _ _ 0 cap (fun state => by trivial) _ before).mono (by omega)
  intro initial reached
  apply (om_bind_cost _ _ cap 0 (bounded initial.beacons (envPartH initial.server.world))
    (fun result current => by trivial) reached).mono (by omega)

/-- Starting only the per-call observation list empty preserves the whole actual allowance and reached Word. -/
theorem run_observed_cost
    (work : OM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (cap : Nat) (bounded : ∀ before, (work.run before).IsTotalQueryBound cap)
    (before : StateH n source P KemSK) : ((runObservedH work).run before).IsTotalQueryBound cap := by
  simpa only [runObservedH, StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using bounded ([], before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_bind_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_bind_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_base_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_base_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.world_restrict_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.world_restrict_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_program_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_program_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.frontend_observed_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.frontend_observed_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.om_bind_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.om_bind_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_observed_work_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_observed_work_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.run_observed_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.run_observed_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_bind_cost includes [
  OracleComp.isTotalQueryBound_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_program_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_bind_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.frontend_observed_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.world_restrict_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.effects_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_native_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.om_bind_cost includes [
  OracleComp.isTotalQueryBound_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_observed_work_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.om_bind_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bm_base_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.world_restrict_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.run_observed_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]
