-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsStartup

/-! The original record challenger supplies its complete public class bill internally through literal startup. Test and Fresh retain ONE chosen send; no endpoint caller supplies a backend or whole-run resource certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsCtxRoute

private theorem record_sample_then {A B : Type} (kind : QueryClass) (work : ProbComp A)
    (next : A → OracleComp AdaptiveCtxDynamicKnownKeys.Spec B) (amount : Nat)
    (bounded : ∀ value, (next value).IsQueryBoundP (classPredicate kind) amount) :
    (Sampling.sample work >>= next).IsQueryBoundP (classPredicate kind) amount := by
  simpa only [Nat.zero_add] using isQueryBoundP_bind (sampling_class kind work) (fun value _ => bounded value)

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error A : Type}
variable {base : OracleSpec I}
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
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
variable (index : Fin (budget.accept + budget.finish)) (direction : Direction) (depth : Nat) (winning : Bool)
variable [AdapterServerConstructorPrimitive.Standard]

/-- The complete original record startup has its actual public class bill at every direction and depth, internally supplied from LiveRespects. -/
theorem record_startup_class (kind : QueryClass) (qRead : Nat)
    (respects : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication)) :
    (ctxRun (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning).IsQueryBoundP
      (classPredicate kind) (publicBill kind budget) := by
  unfold ctxRun ctxRunOf
  apply record_sample_then
  intro actual
  split
  · exact isQueryBoundP_pure _ _ _
  · apply record_sample_then
    intro prepared
    apply record_sample_then
    intro world
    unfold slotReadyRun
    rw [isQueryBoundP_map_iff]
    exact record_ready_class kind _ index.val target world _ direction depth bounds adversary qRead respects previous _

/-- The same complete record challenger retains the internally established entered-plaintext bound, with no caller size assumption. -/
theorem record_startup_fits :
    (ctxRun (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning).AllQueriesSatisfy
      (PlaintextFits (RegistrationNativePlaintextPredicates.payloadCap bounds)) := by
  unfold ctxRun
  exact startup_fits configuration target index.val identityIndex identifier rng previous
    (recordUpper (source := source) (setup := setup) target bounds) adversary
    (fun _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH) direction depth bounds

/-- Required probe-free record bills for the literal challenger, including all startup failures, current states and cumulative plaintext bytes. -/
theorem run_bounds (qRead : Nat)
    (respects : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication)) :
    let result := ctxRun (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning
    result.IsQueryBoundP HashRoute (qHashRun budget qRead) ∧
      result.IsQueryBoundP (TargetClass SourceSeal) (qSeal budget) ∧
      result.IsQueryBoundP (TargetClass IsRawQuery) (qRaw budget) ∧ PlaintextBound result (qBytes bounds budget) := by
  dsimp only
  have hash := record_startup_class (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning .hash qRead respects
  have selectedSeal := record_startup_class (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning .seal qRead respects
  have raw := record_startup_class (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning .raw qRead respects
  rw [bill_seal_eq] at selectedSeal
  rw [bill_raw_eq] at raw
  refine ⟨hash.mono (bill_hash_le budget qRead), selectedSeal, raw, ?_⟩
  exact plaintext_of_seals _ _ _ selectedSeal
    (record_startup_fits (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth winning)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_startup_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_startup_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_startup_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_startup_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.run_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.run_bounds

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_startup_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_ready_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.sampling_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_startup_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.startup_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.run_bounds includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_startup_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_startup_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.plaintext_of_seals,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bill_hash_le]
