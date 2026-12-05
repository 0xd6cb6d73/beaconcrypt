-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterSourceRuntime
/-! Generic analysis traces live in the backend below RustT. An annotation reached before a source operation remains present if that operation fails or diverges. Erasure retains the literal source outcome and all primitive/platform state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterSourceRuntime (M Objects run)
open RegistrationNativePlatformPublicAdapterStore (Store)
open RegistrationNativePlatformSdkReification (Backend)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P Trace A : Type}

def eraseStore (before : Store n KemSK R (P × Trace)) : Store n KemSK R P :=
  { before with backend := (before.backend.1, before.backend.2.1) }

def eraseOutcome
    (result : RustM (A × Objects R) × (Backend n KemSK × (P × Trace))) :
    RustM (A × Objects R) × (Backend n KemSK × P) :=
  (result.1, result.2.1, result.2.2.1)

noncomputable def lift (operation : M n KemSK R P A) : M n KemSK R (P × Trace) A :=
  fun objects => ⟨fun before => (fun result => (result.1, result.2.1, result.2.2, before.2.2)) <$>
    (operation.run objects).run.run (before.1, before.2.1)⟩

theorem run_lift (operation : M n KemSK R P A) (before : Store n KemSK R (P × Trace)) :
    run (lift operation) before =
      (fun result => (result.1, result.2.1, result.2.2, before.backend.2.2)) <$>
        run operation (eraseStore before) := rfl

theorem lift_erase (operation : M n KemSK R P A) (before : Store n KemSK R (P × Trace)) :
    eraseOutcome <$> run (lift operation) before = run operation (eraseStore before) := by
  rw [run_lift, Functor.map_map]
  exact LawfulFunctor.id_map _

/-- Annotation can inspect source objects privately but exposes only Unit as its reply. -/
def annotate (update : Objects R → Trace → Trace) : M n KemSK R (P × Trace) Unit :=
  fun objects => ⟨fun before => pure (.ok ((), objects), before.1, before.2.1, update objects before.2.2)⟩

theorem run_annotate (update : Objects R → Trace → Trace) (before : Store n KemSK R (P × Trace)) :
    run (annotate update) before = pure
      (.ok ((), RegistrationNativePlatformPublicAdapterSourceRuntime.objects before),
        before.backend.1, before.backend.2.1,
        update (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) before.backend.2.2) := rfl

/-- The pre-operation annotation survives all outcomes, including outer Rust failure and divergence. -/
theorem run_annotate_lift (update : Objects R → Trace → Trace) (operation : M n KemSK R P A)
    (before : Store n KemSK R (P × Trace)) :
    run (annotate update >>= fun _ => lift operation) before =
      (fun result => (result.1, result.2.1, result.2.2,
        update (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) before.backend.2.2)) <$>
        run operation (eraseStore before) := by
  rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind, run_annotate, pure_bind]
  rfl

theorem annotate_lift_erase (update : Objects R → Trace → Trace) (operation : M n KemSK R P A)
    (before : Store n KemSK R (P × Trace)) :
    eraseOutcome <$> run (annotate update >>= fun _ => lift operation) before =
      run operation (eraseStore before) := by
  rw [run_annotate_lift, Functor.map_map]
  exact LawfulFunctor.id_map _

/-- Per-command erasure composes for every adaptive original client, preserving Rust stopping behavior. -/
theorem program {Q : Type} {spec : OracleSpec Q}
    (traced : QueryImpl spec (M n KemSK R (P × Trace)))
    (plain : QueryImpl spec (M n KemSK R P))
    (queries : ∀ query before,
      eraseOutcome <$> run (traced query) before = run (plain query) (eraseStore before))
    (work : OracleComp spec A) (before : Store n KemSK R (P × Trace)) :
    eraseOutcome <$> run (simulateQ traced work) before =
      run (simulateQ plain work) (eraseStore before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, RegistrationNativePlatformPublicAdapterSourceRuntime.run_pure, map_pure]
    rfl
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,
      RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind, map_bind]
    rw [← queries query before, bind_map_left]
    apply bind_congr
    rintro ⟨reply, after⟩
    cases reply with
    | fail error | div => rfl
    | ok pair => exact ih pair.1 (RegistrationNativePlatformPublicAdapterSourceRuntime.join pair.2 after)

variable {B : Type}

/-- Runs an actual source callback once; only a normal returned value can append a post-operation observation. -/
noncomputable def observe (operation : M n KemSK R P A)
    (update : A → Objects R → Trace → Trace) (project : A → B) : M n KemSK R (P × Trace) B :=
  fun objects => ⟨fun before => (fun result =>
    match result.1 with
    | .ok (value, after) => (.ok (project value, after), result.2.1, result.2.2, update value after before.2.2)
    | .fail error => (.fail error, result.2.1, result.2.2, before.2.2)
    | .div => (.div, result.2.1, result.2.2, before.2.2)) <$>
      (operation.run objects).run.run (before.1, before.2.1)⟩

def projectOutcome (project : A → B)
    (result : RustM (A × Objects R) × (Backend n KemSK × P)) :
    RustM (B × Objects R) × (Backend n KemSK × P) :=
  ((Prod.map project id <$> result.1), result.2)

theorem run_observe (operation : M n KemSK R P A)
    (update : A → Objects R → Trace → Trace) (project : A → B)
    (before : Store n KemSK R (P × Trace)) :
    run (observe operation update project) before =
      (fun result => match result.1 with
        | .ok (value, after) => (.ok (project value, after), result.2.1, result.2.2, update value after before.backend.2.2)
        | .fail error => (.fail error, result.2.1, result.2.2, before.backend.2.2)
        | .div => (.div, result.2.1, result.2.2, before.backend.2.2)) <$>
        run operation (eraseStore before) := rfl

theorem observe_erase (operation : M n KemSK R P A)
    (update : A → Objects R → Trace → Trace) (project : A → B)
    (before : Store n KemSK R (P × Trace)) :
    eraseOutcome <$> run (observe operation update project) before =
      projectOutcome project <$> run operation (eraseStore before) := by
  rw [run_observe, Functor.map_map]
  congr 1
  funext result
  rcases result with ⟨outcome, after⟩
  cases outcome <;> rfl

/-- Projection changes only a normal reply and never hides terminal primitive/platform state. -/
theorem run_map (project : A → B) (operation : M n KemSK R P A) (before : Store n KemSK R P) :
    run (project <$> operation) before = projectOutcome project <$> run operation before := by
  change run (operation >>= fun value => pure (project value)) before = _
  rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind, map_eq_bind_pure_comp]
  apply bind_congr
  rintro ⟨reply, after⟩
  cases reply with
  | fail error | div => rfl
  | ok pair => rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.run_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.run_lift
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.lift_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.lift_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.run_annotate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.run_annotate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.run_annotate_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.run_annotate_lift
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.annotate_lift_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.annotate_lift_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.run_observe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.run_observe
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.observe_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.observe_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.run_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift.run_map
