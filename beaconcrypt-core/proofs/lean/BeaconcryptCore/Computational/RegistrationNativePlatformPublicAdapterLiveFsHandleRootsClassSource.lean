-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRawSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsPreservation
/-! The actual roots query class discharges the complete word comparison and both invariant preservation obligations of the promoted view layer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput)

attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VQuery tau lower)

/-- Every actual roots-class query satisfies the full F21t word equation at the original pinned compiler. -/
theorem roots_word : ∀ root query state, queryClass query = .roots → InvW cfg.setup.hmac state →
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target) (tau (interp cfg root) query)).run state) =
      (wordB cfg index target root query).run (projW cfg.setup.source root state) := by
  intro root query state belongs prior
  obtain ⟨parsed, raw, rfl⟩ := roots_shape query belongs
  have compared := low_accept_source cfg index root parsed raw state prior
  simp only [tau, simulateQ_map, simulateQ_spec_query, wordH, StateT.run_map,
    Functor.map_map, wordB, lower, Prod.map_def, id_eq] at compared ⊢
  convert compared using 1
  rfl

/-- The actual roots class discharges all three layer obligations without a caller whole-method or callback premise. -/
theorem roots_laws : ClassLaws cfg index target .roots :=
  ⟨roots_presH cfg index target, roots_presB cfg index target, roots_word cfg index target⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.roots_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.roots_word
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.roots_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.roots_laws
