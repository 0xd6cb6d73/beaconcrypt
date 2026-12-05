-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterSourceTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCapture
/-! A source stage log can be folded through a neutral observation homomorphism while preserving the joint actual reply and physical source state. The instantiated classical capture ignores precisely the stage constructors. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterSourceTrace (recorded)
variable {Q S Log T A : Type} {spec : OracleSpec Q}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Neutral stage observations can be removed without losing the pre-existing folded history or any physical poststate. -/
theorem neutral (implementation : QueryImpl spec (StateT S m))
    (observe : (query : spec.Domain) → spec.Range query → List Log)
    (fold : List Log → T)
    (unchanged : ∀ log query reply, fold (log ++ observe query reply) = fold log)
    (work : OracleComp spec A) (before : S × List Log) :
    (fun result => (result.1, (result.2.1, fold result.2.2))) <$>
      (simulateQ (recorded implementation observe) work).run before =
    (fun result => (result.1, (result.2, fold before.2))) <$>
      (simulateQ implementation work).run before.1 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query,
      StateT.run_bind, StateT.run_bind]
    simp only [recorded, StateT.run, map_bind, bind_map_left]
    apply bind_congr
    rintro ⟨reply, after⟩
    simpa only [StateT.run, unchanged] using ih reply (after, before.2 ++ observe query reply)

/-- A local joint source-step law lifts to arbitrary adaptive source continuations, retaining the same folded prefix. -/
theorem program (left : QueryImpl spec (StateT (S × List Log) m)) (right : QueryImpl spec (StateT S m))
    (fold : List Log → T)
    (steps : ∀ query before,
      (fun result => (result.1, (result.2.1, fold result.2.2))) <$> (left query).run before =
      (fun result => (result.1, (result.2, fold before.2))) <$> (right query).run before.1)
    (work : OracleComp spec A) (before : S × List Log) :
    (fun result => (result.1, (result.2.1, fold result.2.2))) <$> (simulateQ left work).run before =
    (fun result => (result.1, (result.2, fold before.2))) <$> (simulateQ right work).run before.1 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query,
      StateT.run_bind, StateT.run_bind, map_bind, map_bind]
    have same := congrArg (fun computation : m (spec.Range query × (S × T)) => do
      let reached ← computation
      (fun result : A × S => (result.1, (result.2, reached.2.2))) <$>
        (simulateQ right (next reached.1)).run reached.2.1) (steps query before)
    simp only [bind_map_left] at same
    refine Eq.trans ?_ same
    apply bind_congr
    rintro ⟨reply, after⟩
    exact ih reply after

/-- A constant folded observation law fixes the observation on every actual supported packet. -/
theorem constant_support {X Y Z : Type} (work : ProbComp X) (other : ProbComp Y)
    (fold : X → Z) (fixed : Z)
    (law : fold <$> work = (fun _ => fixed) <$> other)
    (result : X) (supported : result ∈ support work) : fold result = fixed := by
  have reached : fold result ∈ support (fold <$> work) := by
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  rw [law, support_map] at reached
  obtain ⟨_, _, same⟩ := reached
  exact same.symm

/-- Pointwise source-log preservation strengthens existing erasure to joint physical-outcome and folded-history preservation. -/
theorem joint_of_constant {X Y Z : Type} (work : ProbComp X) (erase : X → Y)
    (fold : X → Z) (fixed : Z) (kept : ∀ result ∈ support work, fold result = fixed) :
    (fun result => (erase result, fold result)) <$> work =
      (fun result => (result, fixed)) <$> (erase <$> work) := by
  rw [Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  apply OracleComp.bind_congr_of_forall_mem_support
  intro result supported
  change pure (erase result, fold result) = pure (erase result, fixed)
  rw [kept result supported]

section ClassicalCapture
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type} {source : RegistrationNativeMldsa.Source}
open RegistrationNativePlatformPublicAdapterSourceEvents (Event)
open RegistrationNativePlatformPublicAdapterArchivalCapture (capture Archive)

/-- Only reached callback boundary constructors contribute classical archive entries. -/
theorem capture_stages (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (before : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
    (stages : List RegistrationNativePlatformPublicAdapterSourceTrace.Stage) :
    capture view (before ++ stages.map Event.stage) = capture view before := by
  simp [capture, List.flatMap_append, List.flatMap_map,
    RegistrationNativePlatformPublicAdapterArchivalCapture.event]

/-- The actual source leaf tree preserves the earlier classical capture jointly with every physical reply and poststate, while it appends only actual Stage events. -/
theorem capture_neutral (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (implementation : QueryImpl spec (StateT S m))
    (observe : (query : spec.Domain) → spec.Range query → List RegistrationNativePlatformPublicAdapterSourceTrace.Stage)
    (work : OracleComp spec A) (before : S × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    (fun result => (result.1, (result.2.1, capture view result.2.2))) <$>
      (simulateQ (recorded implementation (fun query reply => (observe query reply).map Event.stage)) work).run before =
    (fun result => (result.1, (result.2, capture view before.2))) <$>
      (simulateQ implementation work).run before.1 :=
  neutral implementation _ (capture view) (fun log query reply => capture_stages view log (observe query reply)) work before
end ClassicalCapture

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold.neutral' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold.neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold.program' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold.constant_support' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold.constant_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold.joint_of_constant' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold.joint_of_constant
