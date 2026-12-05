-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCallbacks
/-! A folded source execution retains the same Rust result, returned objects, actual backend, external platform and chronological classical capture. Rust failure and divergence stop the same continuation. No full source observation log is reconstructed from a disclosed archive. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceFold
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterStore (Store)
open RegistrationNativePlatformPublicAdapterSourceRuntime (M Objects run join objects)
open RegistrationNativePlatformPublicAdapterSourceEvents (Spec Log State Outcome)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive capture fields event)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P A : Type} {source : RegistrationNativeMldsa.Source}

noncomputable def store (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (before : State n KemSK R P) : Store n KemSK R (P × Archive) :=
  {before with backend := (before.backend.1, (before.backend.2.1, capture view before.backend.2.2))}

noncomputable def outcome (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (result : Outcome n KemSK R P A) : RustM (A × Objects R) ×
      (RegistrationNativePlatformSdkReification.Backend n KemSK × (P × Archive)) :=
  (result.1, (result.2.1, (result.2.2.1, capture view result.2.2.2)))

def plain (before : Store n KemSK R (P × Archive)) : Store n KemSK R P :=
  {before with backend := (before.backend.1, before.backend.2.1)}

noncomputable def advance (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (selected : Spec.Domain) (before : Store n KemSK R (P × Archive))
    (result : RustM (Spec.Range selected × Objects R) × (RegistrationNativePlatformSdkReification.Backend n KemSK × P)) : Archive :=
  before.backend.2.2 ++ fields view (objects before) ++ event view (.closed selected result.1 result.2)

noncomputable def query (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (selected : Spec.Domain) (operation : M n KemSK R P (Spec.Range selected)) :
    M n KemSK R (P × Archive) (Spec.Range selected) :=
  fun current => ⟨fun before =>
    (fun result => (result.1, (result.2.1, (result.2.2,
      advance view selected (join current before) result)))) <$>
      run operation (plain (join current before))⟩

theorem run_query (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (selected : Spec.Domain) (operation : M n KemSK R P (Spec.Range selected))
    (before : Store n KemSK R (P × Archive)) :
    run (query view selected operation) before =
      (fun result => (result.1, (result.2.1, (result.2.2, advance view selected before result)))) <$>
        run operation (plain before) := by
  change (fun result => (result.1, (result.2.1, (result.2.2,
    advance view selected (join (objects before) before.backend) result)))) <$>
      run operation (plain (join (objects before) before.backend)) = _
  rw [RegistrationNativePlatformPublicAdapterSourceRuntime.join_objects]

/-- An unobserved source operation keeps the earlier classical history on every actual supported outcome. -/
theorem lift_preserved (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (operation : M n KemSK R P A) (before : State n KemSK R P) (result : Outcome n KemSK R P A)
    (supported : result ∈ support (run
      (RegistrationNativePlatformPublicAdapterSourceLogLift.lift operation) before)) :
    capture view result.2.2.2 = capture view before.backend.2.2 := by
  rw [RegistrationNativePlatformPublicAdapterSourceLogLift.run_lift, support_map] at supported
  obtain ⟨packet, _, same⟩ := supported
  cases same
  rfl

/-- The folded callback uses precisely its same actual physical outcome to extend the capture. -/
theorem callback (view : AdapterPublicWrapperState.MaterialView source KemSK) (selected : Spec.Domain)
    (operation : State n KemSK R P → ProbComp (Outcome n KemSK R P (Spec.Range selected)))
    (neutral : ∀ before result, result ∈ support (operation before) →
      capture view result.2.2.2 = capture view before.backend.2.2)
    (before : State n KemSK R P) :
    outcome view <$> RegistrationNativePlatformPublicAdapterSourceEvents.callback selected operation before =
    (fun result => (result.1, (result.2.1, (result.2.2, advance view selected (store view before) result)))) <$>
      (RegistrationNativePlatformPublicAdapterSourceEvents.outcome <$>
        RegistrationNativePlatformPublicAdapterSourceEvents.callback selected operation before) := by
  unfold outcome
  have same := congrArg (fun work => (fun packet =>
    (packet.1.1, (packet.1.2.1, (packet.1.2.2, packet.2)))) <$> work)
    (RegistrationNativePlatformPublicAdapterArchivalCallbacks.joint view selected operation neutral before)
  simpa only [Functor.map_map,
    RegistrationNativePlatformPublicAdapterSourceEvents.outcome,
    RegistrationNativePlatformPublicAdapterSourceEvents.backend,
    RegistrationNativePlatformPublicAdapterSourceRuntime.objects, advance, store,
    RegistrationNativePlatformPublicAdapterArchivalCallbacks.extended] using same

/-- A joint local fold law lifts through the actual short-circuiting source interpreter, including its exact failure and divergence behavior. -/
theorem program {Q : Type} {spec : OracleSpec Q}
    (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (left : QueryImpl spec (M n KemSK R (P × Log n KemSK R P)))
    (right : QueryImpl spec (M n KemSK R (P × Archive)))
    (queries : ∀ selected before, outcome view <$> run (left selected) before = run (right selected) (store view before))
    (work : OracleComp spec A) (before : State n KemSK R P) :
    outcome view <$> run (simulateQ left work) before = run (simulateQ right work) (store view before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, RegistrationNativePlatformPublicAdapterSourceRuntime.run_pure, map_pure]
    rfl
  | query_bind selected next ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,
      RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind, map_bind]
    rw [← queries selected before, bind_map_left]
    apply bind_congr
    rintro ⟨reply, after⟩
    cases reply with
    | fail error | div => rfl
    | ok pair => exact ih pair.1 (join pair.2 after)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceFold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceFold.run_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceFold.run_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceFold.lift_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceFold.lift_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceFold.callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceFold.callback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceFold.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceFold.program
