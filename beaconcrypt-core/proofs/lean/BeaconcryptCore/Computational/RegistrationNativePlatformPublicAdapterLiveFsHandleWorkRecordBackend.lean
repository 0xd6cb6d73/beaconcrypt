-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives

/-! Actual record backend costs retain persistent primitive/cache state, platform state and the complete attempted-frame journal. Opaque and known chain steps both retain the original cell query, separately from native hash/writer coins. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {I KemSK P E Reader Response : Type} {base : OracleSpec I}

/-- A uniform native record allowance retains the original64-coin hash and dynamic writer reservation. -/
def recordBackendCost (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Nat := 64 + caps.bytes

/-- Every actual logged native request is bounded at every primitive/platform/frame state. -/
theorem record_backend_cost (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (bytesBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound caps.bytes)
    (query : RawCtxMixedOwner.NativeSpec.Domain) (primitive : PqxdhRecordLiftWorld.Primitive)
    (before : P × List RawCtxReceive.DecodedFrame) :
    (((nativeBackendH setup codec reserve query).run primitive).run before).IsTotalQueryBound (recordBackendCost caps) := by
  have bounded := RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.primitives_draws
    setup codec reserve caps.bytes bytesBound query primitive before.1
  have fee : RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.cost caps.bytes query ≤ recordBackendCost caps := by
    unfold RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.cost recordBackendCost
    split_ifs <;> omega
  change (simulateQ coins (((RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend
    setup codec reserve query).run primitive).run before)).IsTotalQueryBound (recordBackendCost caps)
  apply coins_cost _ (recordBackendCost caps)
  simpa only [RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend,
    StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using bounded.mono fee

/-- Literal cell/coin forwarding keeps every reply and the full platform/frame state, with one query. -/
theorem record_cell_cost (query : (CellService.Spec + unifSpec).Domain)
    (before : P × List RawCtxReceive.DecodedFrame) :
    ((cellH query).run before).IsTotalQueryBound 1 := by
  simpa only [cellH, StateT.lift, StateT.run, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using
    (show (liftM ((CellService.Spec + unifSpec).query query) : OracleComp (CellService.Spec + unifSpec) _).IsTotalQueryBound 1 from by
      simp [IsTotalQueryBound, isQueryBound_query_iff])

/-- Every actual known or opaque chain step retains its single component query and next-chain/material reply. -/
theorem chain_step_cost (chain : ChainH) : (chainStep chain).IsTotalQueryBound 1 := by
  have bounded : (RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step chain.2).IsTotalQueryBound 1 := by
    cases chain.2 <;>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step, bind_pure_comp,
        IsTotalQueryBound, isQueryBound_map_iff]
    all_goals simp [isQueryBound_query_iff]
  have forwarded := bounded.simulateQ_of_step (impl := lineageCells chain.1) (fun query => by
    cases query <;> dsimp only [lineageCells]
    all_goals exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide))
  simpa only [chainStep, IsTotalQueryBound, isQueryBound_map_iff] using forwarded

/-- Original KDF charging retains the actual one-query next-chain/material reply and full reached state. -/
theorem record_derive_cost (chain : ChainH) (primitive : PqxdhRecordLiftWorld.Primitive)
    (before : P × List RawCtxReceive.DecodedFrame) :
    (((deriveH (cellH (P := P)) chain).run primitive).run before).IsTotalQueryBound 1 := by
  change (((fun result => (result,
    RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive primitive)) <$>
    simulateQ (cellH (P := P)) (chainStep chain)).run before).IsTotalQueryBound 1
  rw [StateT.run_map]
  simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
    state_program_cost (cellH (P := P)) (chainStep chain) 1 1 (chain_step_cost chain)
      (fun query state => record_cell_cost query state) before

/-- Nested-state simulation retains both changing state layers in the same structural query bound. -/
theorem nested_program_cost {ι κ σ τ A : Type} {spec : OracleSpec ι} {targetSpec : OracleSpec κ}
    (impl : QueryImpl spec (StateT σ (StateT τ (OracleComp targetSpec))))
    (work : OracleComp spec A) (count stepCost : Nat) (bounded : work.IsTotalQueryBound count)
    (step : ∀ query first second, (((impl query).run first).run second).IsTotalQueryBound stepCost)
    (first : σ) (second : τ) :
    (((simulateQ impl work).run first).run second).IsTotalQueryBound (count * stepCost) := by
  have flattened : ∀ query current, ((impl.flattenStateT query).run current).IsTotalQueryBound stepCost := by
    intro query current
    simpa only [QueryImpl.flattenStateT, StateT.run, StateT.mk,
      IsTotalQueryBound, isQueryBound_map_iff] using step query current.1 current.2
  have result := state_program_cost impl.flattenStateT work count stepCost bounded flattened (first, second)
  rw [OracleComp.simulateQ_flattenStateT_run] at result
  simpa only [bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using result

/-- Complementary selective syntax allowances give a total allowance without any reply/state restriction. -/
theorem split_query_cost {ι A : Type} {spec : OracleSpec ι}
    (predicate : spec.Domain → Prop) [DecidablePred predicate] (work : OracleComp spec A)
    (first second : Nat) (left : work.IsQueryBoundP predicate first)
    (right : work.IsQueryBoundP (fun query => ¬ predicate query) second) :
    work.IsTotalQueryBound (first + second) := by
  induction work using OracleComp.inductionOn generalizing first second with
  | pure value => trivial
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at left right
    rw [isTotalQueryBound_query_bind_iff]
    by_cases chosen : predicate query
    · simp [chosen] at left right
      have positive := left.1
      constructor
      · omega
      · intro answer
        exact (ih answer (first - 1) second (left.2 answer) (right answer)).mono (by omega)
    · simp [chosen] at left right
      have positive := right.1
      constructor
      · omega
      · intro answer
        exact (ih answer first (second - 1) (left answer) (right.2 answer)).mono (by omega)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.recordBackendCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.recordBackendCost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_backend_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_backend_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_cell_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_cell_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.chain_step_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.chain_step_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_derive_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_derive_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.nested_program_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.nested_program_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.split_query_cost' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.split_query_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_backend_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.primitives_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.chain_step_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_derive_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.chain_step_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_program_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.nested_program_cost includes [
  OracleComp.simulateQ_flattenStateT_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.split_query_cost includes [
  OracleComp.isQueryBoundP_query_bind_iff]
