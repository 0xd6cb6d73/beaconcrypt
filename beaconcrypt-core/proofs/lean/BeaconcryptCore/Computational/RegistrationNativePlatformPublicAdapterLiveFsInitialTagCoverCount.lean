-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverShape
/-! The same original initial template bounds the literal root labels of its tagged prepared run. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsInitialTag
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (logged)
open PqxdhCorrelatedExpand (RootSpec)
open PqxdhCorrelatedExtractFamily (Message)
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
variable (budget : PqxdhDeploymentInterface.Budget)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Original Accept and Finish budgets bound the SAME prepared initial byte-decision run. -/
theorem initial_literal_roots (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects budget qRead (adversary publication))
    (previous : P) (ready : Ready) (target : Session) (bit winning : Bool) :
    (initialLiteralRoot (n := n) configuration budget adversary guess previous ready target bit winning).IsQueryBoundP
      PqxdhCorrelatedExpandHybrid.IsRoot (budget.accept + budget.finish) := by
  unfold initialLiteralRoot initialLiteralRootAt
  apply RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client_roots
  exact RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.template_roots setup.source budget target winning
    (guess ready.initial.public) bit ready.initial.created ready.initial.credential (adversary ready.initial.public)
    qRead (bounded ready.initial.public)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Retaining the captured dispatch tag changes no query in that SAME initial run. -/
theorem initial_tagged_roots (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects budget qRead (adversary publication))
    (previous : P) (ready : Ready) (target : Session) (bit winning : Bool) :
    (initialTagged (n := n) configuration budget adversary guess previous ready target bit winning).IsQueryBoundP
      PqxdhCorrelatedExpandHybrid.IsRoot (budget.accept + budget.finish) := by
  have erased := initial_literal_roots configuration budget adversary guess qRead bounded previous ready target bit winning
  rw [← tag_erase_initial] at erased
  simpa only [isQueryBoundP_map_iff] using erased

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual returned root-label log obeys the same bound, including repeated labels. -/
theorem initial_logged_roots (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects budget qRead (adversary publication))
    (previous : P) (ready : Ready) (target : Session) (bit winning : Bool)
    (result : (Bool × Option Message) × List Message)
    (called : result ∈ support (logged (initialTagged (n := n) configuration budget adversary guess previous ready target bit winning))) :
    result.2.length ≤ budget.accept + budget.finish := by
  have counted := initial_tagged_roots configuration budget adversary guess qRead bounded previous ready target bit winning
  have reached := RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_bound _
    (budget.accept + budget.finish) counted [] result called
  simpa only [List.length_nil, Nat.zero_add] using reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_literal_roots includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.template_roots, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client_roots]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_tagged_roots includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_literal_roots, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag.tag_erase_initial]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_logged_roots includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_tagged_roots, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_literal_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_literal_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_tagged_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_tagged_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_logged_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_logged_roots
