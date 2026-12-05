-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealViewFoundations
/-! The actual initialized record ideal has a common public-view distribution for both test bits. The proof binds the original optional startup packet before its single preparation and world, uses the accepted masked adaptive comparison at the same initialized state, and retains constructor absence. The original CTX random endpoint is exactly its original decision applied to the result-valued lazy run. Eligibility and the winning guess split only on actual fixed-bit support, where the stored-bit theorem supplies the bit internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView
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

/-- The F28 random ideal is exactly its complete original decision applied to the original result-valued probed run, at every site. -/
theorem ideal_eq (winning : Bool) :
  RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ideal (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess winning =
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision setup.source budget filter guess target index direction depth winning <$>
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealLazy (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ideal,
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxClient,
    RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probingClient,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.ideal_run,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealLazy]
  cases winning with
  | false => rfl
  | true => rw [RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRun_winning]

/-- On every actual supported fixed-bit run, eligibility is the public-view event and winning is eligibility together with the guess equalling that bit. -/
theorem decision_split (hcell : (direction, depth) ≠ (.serverToBeacon, 0)) (bit : Bool)
    (result : RO source KemSK A)
    (reached : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealRun (n := n)
      configuration target identityIndex identifier rng previous bounds adversary index direction depth bit)) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision setup.source budget filter guess target index direction depth false result.1 =
        eligR setup.source filter guess target index direction depth (viewR result) ∧
      RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision setup.source budget filter guess target index direction depth true result.1 =
        (eligR setup.source filter guess target index direction depth (viewR result) && decide (guessR guess (viewR result) = bit)) := by
  classical
  by_cases bad : RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.badOut result
  · rw [RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_bad (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth hcell filter guess bit false result reached bad,
      RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_bad (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth hcell filter guess bit true result reached bad,
      view_bad result bad, failed_elig]
    constructor <;> rfl
  · exact split_good setup.source filter guess target index direction depth bit result bad
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.bit_stored (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth bit result reached)

/-- The common view law is the actual fixed-false run's view. -/
noncomputable def idealCommon : ProbComp (ViewR source KemSK A) :=
  viewR <$> RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealRun (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth false

omit standard in
/-- At the same successful startup, preparation and world, the complete original slot-run view has the same law for both bits. -/
theorem view_slot (hcell : (direction, depth) ≠ (.serverToBeacon, 0))
    (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) :
    viewR <$> RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slotRun configuration target index.val previous bounds adversary direction depth
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst false) world ready prepared =ᵈ
      viewR <$> RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slotRun configuration target index.val previous bounds adversary direction depth
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst true) world ready prepared := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_slot configuration target previous bounds adversary index direction depth ready prepared world false,
    RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_slot configuration target previous bounds adversary index direction depth ready prepared world true]
  have masked := (RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_masked_initial configuration target previous bounds index direction depth ready prepared world hcell
    (adversary ready.initial.public)).map (viewM direction depth ready.initial.public world)
  simpa only [Functor.map_map, Function.comp_def, ← view_factor direction depth hcell, postR] using masked

/-- The view distribution is independent of the fixed test bit, binding the original optional startup packet before its single preparation and world. -/
theorem ideal_view (hcell : (direction, depth) ≠ (.serverToBeacon, 0)) :
    ∀ bit, viewR <$> RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealRun (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth bit =ᵈ
      idealCommon (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth := by
  intro bit
  cases bit
  · exact EvalDistEq.rfl
  · refine EvalDistEq.symm ?_
    unfold idealCommon RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealRun
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.runWith
    simp only [map_bind]
    apply EvalDistEq.bind_right
    intro actual
    cases optional : actual.val.1.ready with
    | none => exact EvalDistEq.rfl
    | some ready =>
        simp only [map_bind]
        apply EvalDistEq.bind_right
        intro prepared
        apply EvalDistEq.bind_right
        intro world
        exact view_slot configuration target previous bounds adversary index direction depth hcell ready prepared world

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ideal_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ideal_eq
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ideal_eq includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealRun.ideal_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxRun_winning]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.decision_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.decision_split
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.decision_split includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_bad,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.bit_stored,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.split_good]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.idealCommon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.idealCommon
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.idealCommon includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealRun]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.view_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.view_slot
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.view_slot includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_masked_initial,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.view_factor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ideal_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ideal_view
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.ideal_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealView.view_slot]
