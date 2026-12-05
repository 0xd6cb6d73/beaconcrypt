-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsWorkBill
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor
/-! Actual post-run resources and actual entry-oracle value counts retain the original public and post budgets. Pure output observers add no query; post certificates hold at every terminal backend/platform state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
variable {n : Nat} {I KemSK P E : Type} {base : OracleSpec I}
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {R Error : Type} {source : RegistrationNativeMldsa.Source}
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
variable {Value Out Observed : Type}
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual adaptive post adversary has its original uniform and submitted-byte resources under any pure output observer and every incoming terminal native backend/platform state. -/
theorem post_resources
    (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (postCaps : Fin 3 → Nat)
    (bounded : ∀ publication value reveal,
      RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects postCaps (second publication value reveal))
    (initial : RegistrationNativeExperiment.Initial n KemSK source) (value : RustM Value) (reveal : Reveal)
    (observe : Out → Observed) (before : RegistrationNativePlatformSdkReification.Backend n KemSK × P) :
    RegistrationNativePlatformPublicAdapterArchivalPostBounds.Resources setup checks configuration.agreement.representation
      initial.created postCaps (observe <$> second initial.public value reveal) before := by
  apply RegistrationNativePlatformPublicAdapterArchivalPostBounds.resources
  intro selected
  exact (isQueryBoundP_map_iff _ _ _).mpr (bounded initial.public value reveal selected)
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual archival entry client makes at most A+F entry-value requests from original public boundedness; preparation, capture, Get and adaptive post work add none. -/
theorem entry_count (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (first : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (previous : P)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects .P budget (first publication))
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient configuration bounds .P first after budget previous
      initial selectedAccept selected).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := PqxdhServerAuthKeySchedule.Output))
      (budget.accept + budget.finish) :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entry_bounded configuration bounds .P first after budget previous
    bounded initial selectedAccept selected
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.post_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.post_resources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.entry_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.entry_count
