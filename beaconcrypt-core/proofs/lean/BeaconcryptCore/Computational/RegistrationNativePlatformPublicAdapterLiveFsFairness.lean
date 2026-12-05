-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness
/-! The original record ideal is exactly fair. Its first server-to-beacon cell has zero eligibility and winning mass; at every other cell the accepted supported decision split and common view law make the uniform bit independent of the visible result. The original optional startup and every existing execution premise are retained. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Rng Error A : Type} {base : OracleSpec I}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := Rng) (Error := Error) (source := source) setup checks)
variable [standard : AdapterServerConstructorPrimitive.Standard]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (identityIndex : Nat) (identifier : U64) (rng : Rng) (previous : P)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) A)
variable (index : Fin (budget.accept + budget.finish)) (direction : Direction) (depth : Nat)
variable (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool)
/-- The probability of the original random ideal is the original decision on the hoisted fixed-bit run, with the same optional startup. -/
theorem avg_pr (winning : Bool) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ideal (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess winning] {true} =
      Pr{let bit ← $ᵗ Bool; let result ← (RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealRun (n := n)
        configuration target identityIndex identifier rng previous bounds adversary index direction depth bit)}[
          RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision setup.source budget filter guess target index direction depth winning result.1 = true] := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealView.ideal_eq configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess winning,
    ← prEvent_eq_evalDist_singleton]
  have equal := (RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.ideal_hoist (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth).prEvent_eq
    (fun result => RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision setup.source budget filter guess target index direction depth winning result = true)
  simpa only [prEvent_map, Function.comp_def, map_bind, Functor.map_map] using equal

/-- Away from the first server-to-beacon cell, the original ideal is exactly fair by its actual supported decision split and common view law. -/
theorem off_cell_fair (hcell : (direction, depth) ≠ (.serverToBeacon, 0)) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ideal (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess true] {true} =
      2⁻¹ * 𝒟[RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ideal (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess false] {true} := by
  let run := fun bit => RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealRun (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth bit
  rw [avg_pr configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess true,
    avg_pr configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess false]
  change Pr{let bit ← $ᵗ Bool; let result ← run bit}[RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision setup.source budget filter guess target index direction depth true result.1 = true] =
    2⁻¹ * Pr{let bit ← $ᵗ Bool; let result ← run bit}[RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision setup.source budget filter guess target index direction depth false result.1 = true]
  have winningMass :
      Pr{let bit ← $ᵗ Bool; let result ← run bit}[RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision setup.source budget filter guess target index direction depth true result.1 = true] =
        Pr{let bit ← $ᵗ Bool; let result ← run bit}[RegistrationNativePlatformPublicAdapterLiveFsIdealView.eligR setup.source filter guess target index direction depth (RegistrationNativePlatformPublicAdapterLiveFsIdealView.viewR result) = true ∧ RegistrationNativePlatformPublicAdapterLiveFsIdealView.guessR guess (RegistrationNativePlatformPublicAdapterLiveFsIdealView.viewR result) = bit] := by
    apply prEvent_bind_congr_of_support
    intro bit _
    apply prEvent_congr_of_support
    intro result reached
    rw [(RegistrationNativePlatformPublicAdapterLiveFsIdealView.decision_split configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess hcell bit result reached).2,
      Bool.and_eq_true_iff, decide_eq_true_eq]
  have eligibleMass :
      Pr{let bit ← $ᵗ Bool; let result ← run bit}[RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision setup.source budget filter guess target index direction depth false result.1 = true] =
        Pr{let bit ← $ᵗ Bool; let result ← run bit}[RegistrationNativePlatformPublicAdapterLiveFsIdealView.eligR setup.source filter guess target index direction depth (RegistrationNativePlatformPublicAdapterLiveFsIdealView.viewR result) = true] := by
    apply prEvent_bind_congr_of_support
    intro bit _
    apply prEvent_congr_of_support
    intro result reached
    rw [(RegistrationNativePlatformPublicAdapterLiveFsIdealView.decision_split configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess hcell bit result reached).1]
  rw [winningMass, eligibleMass]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.projected_fair run
    RegistrationNativePlatformPublicAdapterLiveFsIdealView.viewR
    (RegistrationNativePlatformPublicAdapterLiveFsIdealView.idealCommon (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth)
    (RegistrationNativePlatformPublicAdapterLiveFsIdealView.ideal_view configuration target identityIndex identifier rng previous bounds adversary index direction depth hcell)
    (fun value => RegistrationNativePlatformPublicAdapterLiveFsIdealView.eligR setup.source filter guess target index direction depth value = true)
    (RegistrationNativePlatformPublicAdapterLiveFsIdealView.guessR guess)

/-- The first server-to-beacon cell has zero original ideal mass for either winning flag, in the final evalDist notation. -/
theorem first_cell_zero (winning : Bool) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ideal (n := n) configuration target identityIndex identifier rng previous bounds adversary index .serverToBeacon 0 filter guess winning] {true} = 0 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealView.ideal_eq configuration target identityIndex identifier rng previous bounds adversary index .serverToBeacon 0 filter guess winning]
  simpa only [prEvent_eq_evalDist_singleton] using
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.first_cell_lazy_zero (n := n) configuration target identityIndex identifier rng previous bounds adversary index filter guess winning)

/-- The exact record telescope fairness field: winning mass is one half of eligibility mass, at every original permitted depth. -/
theorem fair (_within : depth < RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound budget) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ideal (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess true] {true} =
      2⁻¹ * 𝒟[RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ideal (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess false] {true} := by
  classical
  by_cases cell : (direction, depth) = (.serverToBeacon, 0)
  · rcases Prod.mk.inj cell with ⟨directionEq, depthEq⟩
    subst direction
    subst depth
    rw [first_cell_zero configuration target identityIndex identifier rng previous bounds adversary index filter guess true,
      first_cell_zero configuration target identityIndex identifier rng previous bounds adversary index filter guess false, mul_zero]
  · exact off_cell_fair configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess cell

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.avg_pr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.avg_pr
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.avg_pr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ideal_eq,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.ideal_hoist]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.off_cell_fair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.off_cell_fair
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.off_cell_fair includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.decision_split,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ideal_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.projected_fair,
  prEvent_congr_of_support,
  OracleComp.prEvent_bind_congr_of_support]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.first_cell_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.first_cell_zero
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.first_cell_zero includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor.first_cell_lazy_zero,
  prEvent_eq_evalDist_singleton]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.fair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.fair
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.fair includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.first_cell_zero,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.off_cell_fair]
