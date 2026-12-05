-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRootMean
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop
/-! One original uniform Boolean draw packages the exact per-bit initial root and first-cell games. The root split remains an exact true-mass identity and each loss remains the original finite mean. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)

open RegistrationNativePlatformPublicAdapterLiveFsInitialTag (initialRootPart)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHop (initialCellPart initialCellLoss)
open RegistrationNativePlatformPublicAdapterHybridArithmetic

/-- The original physical initial experiment with one external uniform bit. -/
noncomputable def initialShare (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) : ProbComp Bool := do
  let bit ← $ᵗ Bool
  liveInitialGame (n := n) configuration objects ensureInit serverEd identityIndex identifier rng previous
    budget target winning guess bit adversary

/-- Uniform roots on the same original uniform-bit branch. -/
noncomputable def initialRootAvg (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) : ProbComp Bool := do
  let bit ← $ᵗ Bool
  initialRootUniform (n := n) configuration identityIndex identifier rng previous budget adversary guess target bit winning

/-- The same finite root part, averaged over the original uniform bit. -/
noncomputable def initialRootPartAvg (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) : ProbComp Bool := do
  let bit ← $ᵗ Bool
  initialRootPart (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning

/-- Both original first-cell hops on the same original uniform-bit branch. -/
noncomputable def initialCellAvg (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) : ProbComp Bool := do
  let bit ← $ᵗ Bool
  initialCellPart (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning

/-- Exactly one half of each original per-bit root loss. -/
noncomputable def initialRootLossAvg (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) : ENNReal :=
  (2 : ENNReal)⁻¹ * ∑ bit : Bool,
    initialRootLoss (n := n) configuration identityIndex identifier rng previous budget adversary guess target bit winning

/-- Exactly one half of each original per-bit INIT and first-cell loss. -/
noncomputable def initialCellLossAvg (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) (qRead : Nat) : ENNReal :=
  (2 : ENNReal)⁻¹ * ∑ bit : Bool,
    initialCellLoss (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning qRead

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The original per-bit root replacement bound averaged with the original bit law. -/
theorem root_hop_avg
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects budget qRead (adversary publication))
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool) :
    ENNReal.ofReal ((initialShare (n := n) configuration objects ensureInit serverEd identityIndex identifier rng previous
      budget adversary guess target winning).boolDistance
      (initialRootAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess target winning)) ≤
      initialRootLossAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess target winning := by
  simpa only [initialShare, initialRootAvg, initialRootLossAvg, bit_mean] using
    distance_of_average ($ᵗ Bool)
      (fun bit => liveInitialGame (n := n) configuration objects ensureInit serverEd identityIndex identifier rng previous
        budget target winning guess bit adversary)
      (fun bit => initialRootUniform (n := n) configuration identityIndex identifier rng previous budget adversary guess target bit winning)
      (fun bit => initialRootLoss (n := n) configuration identityIndex identifier rng previous budget adversary guess target bit winning)
      (fun bit _ => initial_root_distance (n := n) configuration objects ensureInit serverEd identityIndex identifier rng previous
        budget adversary guess correct functional qRead bounded target bit winning)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
include objects ensureInit serverEd in
/-- The original per-bit INIT and first-cell bound averaged over the same bit law. -/
theorem cell_hop_avg
    (full : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac) (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects budget qRead (adversary publication))
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    ENNReal.ofReal ((initialRootPartAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess target index winning).boolDistance
      (initialCellAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess target index winning)) ≤
      initialCellLossAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess target index winning qRead := by
  simpa only [initialRootPartAvg, initialCellAvg, initialCellLossAvg, bit_mean] using
    distance_of_average ($ᵗ Bool)
      (fun bit => initialRootPart (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning)
      (fun bit => initialCellPart (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning)
      (fun bit => initialCellLoss (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning qRead)
      (fun bit _ => RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_cell_hop
        (n := n) (configuration := configuration) (budget := budget) (adversary := adversary) (guess := guess)
        (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd)
        identityIndex identifier rng previous target bit index winning full qRead bounded)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
include objects ensureInit serverEd in
/-- The same original Boolean average preserves the exact finite root split. -/
theorem root_split_avg (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects budget qRead (adversary publication))
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool) :
    𝒟[initialRootAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess target winning] {true} =
      ∑ index : Fin (budget.accept + budget.finish),
        𝒟[initialRootPartAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess target index winning] {true} := by
  simp only [initialRootAvg, initialRootPartAvg, ← prEvent_eq_evalDist_singleton, prEvent_bind_eq_sum_fintype]
  simpa only [prEvent_eq_evalDist_singleton,
    RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_root_split
      (n := n) (configuration := configuration) (budget := budget) (adversary := adversary) (guess := guess)
      objects ensureInit serverEd qRead bounded identityIndex identifier rng previous target,
    Finset.mul_sum] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun bit index => Pr{let selected ← $ᵗ Bool}[selected = bit] *
        𝒟[initialRootPart (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning] {true}))

#guard_full_output_values initialShare includes [liveInitialGame]
#guard_full_output_values initialRootAvg includes [initialRootUniform]
#guard_full_output_values initialRootPartAvg includes [initialRootPart]
#guard_full_output_values initialCellAvg includes [initialCellPart]
#guard_full_output_values initialRootLossAvg includes [initialRootLoss]
#guard_full_output_values initialCellLossAvg includes [initialCellLoss]
#guard_full_output_values root_hop_avg includes [distance_of_average, initial_root_distance, bit_mean]
#guard_full_output_values cell_hop_avg includes [distance_of_average, RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_cell_hop, bit_mean]
#guard_full_output_values root_split_avg includes [RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_root_split, prEvent_bind_eq_sum_fintype]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialShare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialShare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootAvg

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootPartAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootPartAvg

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialCellAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialCellAvg

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootLossAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootLossAvg

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialCellLossAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialCellLossAvg

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.root_hop_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.root_hop_avg

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.cell_hop_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.cell_hop_avg

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.root_split_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.root_split_avg
