-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills
/-! Every actual root-family query of the stopped client is charged to its original Accept/Finish callback. Reads, Get and capture metadata add none. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow (clientLow getClient)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead (answer revealKem clientRead)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger (clientLedger)
open RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds (Active)
open RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets (LowAgreement)
variable {n : Nat} {KemSK Value : Type} {source : RegistrationNativeMldsa.Source}



/-- The literal ledger charges its actual agreement requests to precisely Accept and Finish. -/
theorem original_roots (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (before : RegistrationNativeLedger.State) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      serverKid bounds .P query).run before).IsQueryBoundP LowAgreement
      (PqxdhDeploymentCompileSecrecy.wrapCost bounds 3
        (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query)) +
       PqxdhDeploymentCompileSecrecy.wrapCost bounds 5
        (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))) := by
  have accepted := RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.original_step crypto
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    serverKid bounds .P 3 query before
  have finished := RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.original_step crypto
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    serverKid bounds .P 5 query before
  have joined := RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.union_bound _ _ _ _ _ accepted finished
  apply (isQueryBoundP_congr_pred (fun selected => ?_)).mp joined
  rfl

private def classify : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain ⊕
    RegistrationNativePlatformPublicAdapterLiveDisclosure.Request → Option (Fin 14)
  | .inl query => some (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))
  | .inr _ => none
private def allowance (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat) : Option (Fin 14) → Nat
  | some kind => budget.cap kind
  | none => qRead
private def rootCost (bounds : PqxdhDeploymentInterface.FreshBounds) : Option (Fin 14) → Nat
  | some kind => PqxdhDeploymentCompileSecrecy.wrapCost bounds 3 kind + PqxdhDeploymentCompileSecrecy.wrapCost bounds 5 kind
  | none => 0
private theorem classified (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) .P) Value)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead work) (kind : Option (Fin 14)) :
    work.IsQueryBoundP (fun query => classify query = kind) (allowance budget qRead kind) := by
  cases kind with
  | none =>
    apply (isQueryBoundP_congr_pred (fun query => ?_)).mp bounded.2
    cases query <;> simp [classify]
  | some kind =>
    apply (isQueryBoundP_congr_pred (fun query => ?_)).mp (bounded.1 kind)
    cases query <;> simp [classify, RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind]

/-- Each actual public ledger/read callback preserves its complete original root-family bill. -/
theorem ledger_step (crypto : Pqxdh.Crypto)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : ClientState n source KemSK) :
    ((clientLedger crypto created credential policy refused serverKid bounds query).run before).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK)) (rootCost bounds (classify query)) := by
  cases query with
  | inl query =>
    have bounded := original_roots crypto serverKid bounds query before.ledger
    have lower := low_bound (scope query before) _ _ bounded before
    simpa only [clientLedger, QueryImpl.mapStateTBase, StateT.run, StateT.mk, bind_pure_comp,
      isQueryBoundP_map_iff, rootCost, classify] using lower
  | inr request =>
    exact read_zero created credential policy refused request before

/-- The actual whole stopped ledger client has at most Accept+Finish private root queries under the original public budget. -/
theorem ledger_roots (crypto : Pqxdh.Crypto)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) .P) Value)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead work)
    (before : ClientState n source KemSK) :
    ((simulateQ (clientLedger crypto created credential policy refused serverKid bounds) work).run before).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK)) (budget.accept + budget.finish) := by
  have total := FinitePartitionQueryBounds.weighted_bound classify (rootCost bounds) (allowance budget qRead)
    (clientLedger crypto created credential policy refused serverKid bounds) (Active (n := n) (source := source) (KemSK := KemSK))
    work (classified budget qRead work bounded)
    (ledger_step crypto created credential policy refused serverKid bounds) before
  have bill : (∑ kind : Option (Fin 14), rootCost bounds kind * allowance budget qRead kind) = budget.accept + budget.finish := by
    rw [Fintype.sum_option]
    simp [rootCost, allowance, Fin.sum_univ_succ, PqxdhDeploymentCompileSecrecy.wrapCost, PqxdhDeploymentInterface.Budget.cap]
  rw [bill] at total
  exact total

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.original_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.original_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.ledger_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.ledger_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.ledger_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.ledger_roots

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.ledger_roots includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.ledger_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.original_roots,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.original_step]
