-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPackedState
/-! Local source equations compose on their literal reached state. This generic algebra is used only with internally proved actual callback equations, never as a whole-run assumption on a public security endpoint. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemComposition
variable {S T A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

def Models (projection : S → T) (native : StateT S m A) (lower : StateT T m A) : Prop :=
  ∀ before, Prod.map id projection <$> native.run before = lower.run (projection before)

/-- Pure source and compiled returns keep exactly the same projected state. -/
theorem pure_models (projection : S → T) (value : A) :
    Models projection (pure value : StateT S m A) (pure value) := by
  intro before
  simp only [StateT.run_pure, map_pure, Prod.map, id_eq]

/-- Adaptive sequencing retains the exact reached state between the proved local source equations. -/
theorem bind_models (projection : S → T) (native : StateT S m A) (lower : StateT T m A)
    (nativeNext : A → StateT S m B) (lowerNext : A → StateT T m B)
    (first : Models projection native lower) (following : ∀ value, Models projection (nativeNext value) (lowerNext value)) :
    Models projection (native >>= nativeNext) (lower >>= lowerNext) := by
  simp only [Models] at first following
  intro before
  simp only [StateT.run_bind, map_bind]
  simp_rw [following]
  rw [← first before, bind_map_left]
  rfl

/-- Public result conversion keeps the complete source-state correspondence. -/
theorem map_models (projection : S → T) (native : StateT S m A) (lower : StateT T m A)
    (observe : A → B) (same : Models projection native lower) :
    Models projection (observe <$> native) (observe <$> lower) := by
  simpa only [bind_pure_comp] using bind_models projection native lower (fun value => pure (observe value))
    (fun value => pure (observe value)) same (fun value => pure_models projection (observe value))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemComposition
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemComposition.pure_models' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemComposition.pure_models
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemComposition.bind_models' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemComposition.bind_models
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemComposition.map_models' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemComposition.map_models
