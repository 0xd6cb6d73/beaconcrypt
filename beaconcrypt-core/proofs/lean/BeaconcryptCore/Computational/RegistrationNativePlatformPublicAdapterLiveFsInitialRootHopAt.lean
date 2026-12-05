-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRootBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileRouting
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared
/-! The actual per-bit initial template reaches uniform roots through the original KEM, correlated Extract and ordered Expand games, retaining the same prepared client and its internally derived bills. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCompile (liveTemplate liveProgram liveReal template_selected_quiet)
private theorem distance_triangle (first middle last : ProbComp Bool) :
    ENNReal.ofReal (first.boolDistance last) ≤
      ENNReal.ofReal (first.boolDistance middle) + ENNReal.ofReal (middle.boolDistance last) :=
  (ENNReal.ofReal_le_ofReal (ProbComp.boolDistance_triangle first middle last)).trans ENNReal.ofReal_add_le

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
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (winning : Bool) (guess : Value → Bool) (bit : Bool)
variable (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (native : RegistrationNativeKemServerState.State n source × P)
variable (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State)
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
local notation "actualTemplate" => liveTemplate (n := n) setup.source budget target winning guess bit created credential work
local notation "actualProgram" => liveProgram (n := n) (E := E) setup checks budget target winning guess bit created credential work
local notation "actualOther" => RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.other setup ambient (PqxdhJointDhExtractFamily.actualExtract setup.hmac)

private noncomputable def kemHybrid : ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.hybrid setup.baseImpl setup.kem actualOther
    actualProgram budget.create target.2 (native, book)

private noncomputable def extractClient : OracleComp PqxdhCorrelatedExtractFamily.FamilySpec Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.client setup checks ambient budget.create target.2 target.1.val native actualTemplate

private noncomputable def extractGame : ProbComp Bool := PqxdhCorrelatedExtractFamily.randomGame
  (extractClient configuration created credential budget target winning guess bit work native)

/-- The exact initial template's prepared correlated-Expand client uses the original uniform-root game. -/
noncomputable def initialUniformRootAt : ProbComp Bool := PqxdhCorrelatedExpandHybrid.uniformGame
  (RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client setup checks ambient budget.create target.2 target.1.val native actualTemplate)

/-- The same initial client has the original KEM plus correctness, correlated Extract and Accept+Finish Expand loss. -/
noncomputable def initialLossAtSide : ENNReal :=
  RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.loss setup.baseImpl setup.kem actualOther
    actualProgram budget.create target.2 (native, book) +
  ENNReal.ofReal (PqxdhCorrelatedExtractFamily.advantage setup.hmac
    (extractClient configuration created credential budget target winning guess bit work native)) +
  RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.loss setup checks ambient budget.create target.2 target.1.val native actualTemplate
    (budget.accept + budget.finish)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The original initial template reaches uniform roots with every resource and selected-handle cut derived internally. -/
theorem initial_side_distance
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (qRead : Nat)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects budget qRead work) :
    ENNReal.ofReal ((liveReal configuration created credential budget target winning guess bit work
      ((native, PqxdhLiveKemBirth.empty), book)).boolDistance
      (initialUniformRootAt configuration created credential budget target winning guess bit work native)) ≤
      initialLossAtSide configuration created credential budget target winning guess bit work native book := by
  have bills := program_bills (n := n) (E := E) setup checks budget target winning guess bit created credential work qRead bounded
  have templateBills := template_bills (n := n) setup.source budget target winning guess bit created credential work qRead bounded
  have rootBills := template_roots (n := n) setup.source budget target winning guess bit created credential work qRead bounded
  have kemHop := RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.kem_bound setup.baseImpl setup.kem actualOther actualProgram
    budget.create target.2 (native, book) functional bills.1 bills.2.2
  have kemHop' : ENNReal.ofReal ((liveReal configuration created credential budget target winning guess bit work
      ((native, PqxdhLiveKemBirth.empty), book)).boolDistance
      (kemHybrid configuration created credential budget target winning guess bit work native book)) ≤
      RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.loss setup.baseImpl setup.kem actualOther actualProgram
        budget.create target.2 (native, book) := by
    simpa only [liveReal, RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.implementation,
      RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.real,
      RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.project, kemHybrid] using kemHop
  have quiet := template_selected_quiet (n := n) setup.source budget target winning guess bit created credential work
  have quiet' : (actualTemplate).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.SelectedActive (n := n) (source := source) (KemSK := KemSK) target.2.val) 0 := by
    apply (isQueryBoundP_congr_pred (fun query => ?_)).mp quiet
    cases query <;> simp [RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.SelectedActive]
  have family : (kemHybrid configuration created credential budget target winning guess bit work native book) =ᵈ
      PqxdhCorrelatedExtractFamily.realGame setup.hmac
        (extractClient configuration created credential budget target winning guess bit work native) := by
    simpa only [kemHybrid, RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.hybrid, liveProgram, extractClient] using
      RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.hybrid_family setup checks ambient budget.create target.2 target.1.val
        native actualTemplate correct book templateBills.1 quiet'
  have extractHop : ENNReal.ofReal ((kemHybrid configuration created credential budget target winning guess bit work native book).boolDistance
      (extractGame configuration created credential budget target winning guess bit work native)) ≤
      ENNReal.ofReal (PqxdhCorrelatedExtractFamily.advantage setup.hmac
        (extractClient configuration created credential budget target winning guess bit work native)) := by
    have same := family.prEvent_eq (fun result => result = true)
    simp only [extractGame, PqxdhCorrelatedExtractFamily.advantage, ProbComp.boolDistance,
      ← prEvent_eq_evalDist_singleton, same]
    exact le_rfl
  have expandHop := RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.expand_bound setup checks ambient budget.create target.2 target.1.val
    native actualTemplate (budget.accept + budget.finish) rootBills
  have expandHop' : ENNReal.ofReal ((extractGame configuration created credential budget target winning guess bit work native).boolDistance
      (initialUniformRootAt configuration created credential budget target winning guess bit work native)) ≤
      RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.loss setup checks ambient budget.create target.2 target.1.val native actualTemplate
        (budget.accept + budget.finish) := by
    simpa only [extractGame, extractClient, initialUniformRootAt] using expandHop
  have remaining := (distance_triangle
    (kemHybrid configuration created credential budget target winning guess bit work native book)
    (extractGame configuration created credential budget target winning guess bit work native)
    (initialUniformRootAt configuration created credential budget target winning guess bit work native)).trans
      (add_le_add extractHop expandHop')
  have combined := (distance_triangle
    (liveReal configuration created credential budget target winning guess bit work ((native, PqxdhLiveKemBirth.empty), book))
    (kemHybrid configuration created credential budget target winning guess bit work native book)
    (initialUniformRootAt configuration created credential budget target winning guess bit work native)).trans
      (add_le_add kemHop' remaining)
  simpa only [initialLossAtSide, add_assoc] using combined

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialUniformRootAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialUniformRootAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialLossAtSide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialLossAtSide

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initial_side_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initial_side_distance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialUniformRootAt includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.liveTemplate,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initial_side_distance includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.template_bills, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.template_roots, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.program_bills,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.kem_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.hybrid_family,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.expand_bound]
