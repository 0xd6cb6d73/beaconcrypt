-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSecurity
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface
/-! The exact actual source archival program has the existing early ordinary-KEM hop. This endpoint retains the original normalized reveal/post client and all source budgets; its private getter selection is explicitly the current index-zero Early experiment. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemEarlySecurity
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : Setup base KemSK) (checks : Checks)
abbrev Client := RegistrationNativeKemServerState.State n source
abbrev Ambient := RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.Ambient (n := n) (source := source) (E := E)
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Book := RegistrationNativePlatformPublicAdapterArchivalRootService.State
variable (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := source) (E := E))
  (StateT (Client (n := n) (source := source) × P) ProbComp))
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P) (book : Book) (past : Archive)

local notation "extractImpl" => PqxdhJointDhExtractFamily.actualExtract setup.hmac
local notation "client" => RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.program setup checks bounds mode first after past
local notation "other" => RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.other setup ordinary extractImpl

noncomputable def adversary (initial : RegistrationNativeExperiment.Initial n KemSK source) (selected : Fin (budget.create + 1)) :
    PqxdhKemIndCca.OneKeyAdversary setup.kem :=
  RegistrationNativeKemEarlyGame.adversary setup.baseImpl setup.kem other
    (pure ((RegistrationNativeKemServerState.project initial.state, previous), book))
    (client initial) budget.create selected

noncomputable def hybrid (initial : RegistrationNativeExperiment.Initial n KemSK source) (selected : Fin (budget.create + 1)) : ProbComp Bool :=
  RegistrationNativeKemEarlyGame.branch setup.baseImpl setup.kem other
    (pure ((RegistrationNativeKemServerState.project initial.state, previous), book))
    (client initial) budget.create selected false

noncomputable def loss (initial : RegistrationNativeExperiment.Initial n KemSK source) (selected : Fin (budget.create + 1)) : ℝ :=
  (setup.kem.IND_CCA_Advantage (PqxdhInitializerSecrecy.runtimeOfImpl (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl))
    (adversary setup checks ordinary bounds mode first after budget previous book past initial selected).toINDCCA).toReal +
      RegistrationNativeKemEarlyCorrectness.correctnessError setup.baseImpl setup.kem

/-- The exact actual root-aware archival client admits the complete early ordinary-KEM hop, retaining unmatched/absent first-getter executions and paying exactly one CCA and unconditional correctness loss. -/
theorem source_close (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selected : Fin (budget.create + 1)) :
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.real setup checks ordinary extractImpl bounds mode first after previous book past initial).boolDistance
      (hybrid setup checks ordinary bounds mode first after budget previous book past initial selected) ≤
      loss setup checks ordinary bounds mode first after budget previous book past initial selected := by
  have original := RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.selected_source setup checks ordinary extractImpl
    bounds mode first after budget previous book past initial bounded selected
  have equal := original.prEvent_eq (fun result => result = true)
  have bound := RegistrationNativeKemEarlySource.source_close setup.baseImpl setup.kem functional other
    (pure ((RegistrationNativeKemServerState.project initial.state, previous), book)) (client initial) budget.create selected
  simpa only [hybrid, loss, adversary, RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.other, ProbComp.boolDistance, ← prEvent_eq_evalDist_singleton, equal] using bound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemEarlySecurity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemEarlySecurity.source_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemEarlySecurity.source_close
