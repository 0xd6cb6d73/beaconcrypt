-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills
/-! The actual capture-aware stopped ledger client derives private key/reveal bills directly from the original public LiveRespects budget. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow (clientLow getClient)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead (answer revealKem clientRead)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger (clientLedger)
open RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps (Active)
open RegistrationNativeKemBeaconFootprint (Kind)
variable {n : Nat} {KemSK Value : Type} {source : RegistrationNativeMldsa.Source}


/-- Every adaptive low AST preserves its original capability charge through private capture and history updates. -/
theorem low_bound (kind : Kind)
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active kind) cap)
    (before : ClientState n source KemSK) :
    ((simulateQ (clientLow currentScope) work).run before).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK) kind) cap :=
  bounded.simulateQ_run_of_step
    (fun query charged current => by simpa only [charged, ite_true] using low_step kind currentScope query current)
    (fun query quiet current => by simpa only [quiet, ite_false] using low_step kind currentScope query current) before

private def classify : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain ⊕
    RegistrationNativePlatformPublicAdapterLiveDisclosure.Request → Option (Fin 14)
  | .inl query => some (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))
  | .inr _ => none
private def allowance (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat) : Option (Fin 14) → Nat
  | some kind => budget.cap kind
  | none => qRead
private def createCost (bounds : PqxdhDeploymentInterface.FreshBounds) : Option (Fin 14) → Nat
  | some kind => PqxdhDeploymentCompileSecrecy.wrapCost bounds 1 kind
  | none => 0
private def revealCost : Option (Fin 14) → Nat
  | some _ => 0
  | none => 1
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

/-- One literal public ledger request has precisely its original creation allowance, with zero for a read. -/
theorem ledger_create_step (crypto : Pqxdh.Crypto)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : ClientState n source KemSK) :
    ((clientLedger crypto created credential policy refused serverKid bounds query).run before).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK) .create) (createCost bounds (classify query)) := by
  cases query with
  | inl query =>
    have bounded := RegistrationNativePlatformPublicAdapterLiveFsKemCaps.original_step crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      serverKid bounds .P query before.ledger
    have copied : ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        serverKid bounds .P query).run before.ledger).IsQueryBoundP
        (RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active .create)
        (PqxdhDeploymentCompileSecrecy.wrapCost bounds 1
          (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))) := by
      apply (isQueryBoundP_congr_pred (fun selected => ?_)).mp bounded
      simp [RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active,
        RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Creates,
        RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.Creates]
    have lower := low_bound .create (scope query before) _ _ copied before
    simpa only [clientLedger, QueryImpl.mapStateTBase, StateT.run, StateT.mk, bind_pure_comp,
      isQueryBoundP_map_iff, createCost, classify] using lower
  | inr request =>
    simpa only [clientLedger, createCost, classify, reduceCtorEq, ite_false] using
      read_step created credential .create policy refused request before

/-- A public command issues no reveal; the original read allowance covers at most one. -/
theorem ledger_reveal_step (crypto : Pqxdh.Crypto)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : ClientState n source KemSK) :
    ((clientLedger crypto created credential policy refused serverKid bounds query).run before).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK) .reveal) (revealCost (classify query)) := by
  cases query with
  | inl query =>
    have lower := low_bound .reveal (scope query before)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        serverKid bounds .P query).run before.ledger) 0
      (by
        apply (isQueryBoundP_congr_pred (fun selected => ?_)).mp (isQueryBoundP_false _ 0)
        simp [RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active]) before
    simpa only [clientLedger, QueryImpl.mapStateTBase, StateT.run, StateT.mk, bind_pure_comp,
      isQueryBoundP_map_iff, revealCost, classify] using lower
  | inr request =>
    simpa only [clientLedger, revealCost, classify, ite_true] using
      read_step created credential .reveal policy refused request before

/-- The complete actual stopped ledger client creates at most the original public create budget. -/
theorem ledger_creates (crypto : Pqxdh.Crypto)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) .P) Value)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead work)
    (before : ClientState n source KemSK) :
    ((simulateQ (clientLedger crypto created credential policy refused serverKid bounds) work).run before).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK) .create) budget.create := by
  have total := FinitePartitionQueryBounds.weighted_bound classify (createCost bounds) (allowance budget qRead)
    (clientLedger crypto created credential policy refused serverKid bounds) (Active (n := n) (source := source) (KemSK := KemSK) .create)
    work (classified budget qRead work bounded)
    (ledger_create_step crypto created credential policy refused serverKid bounds) before
  have bill : (∑ kind : Option (Fin 14), createCost bounds kind * allowance budget qRead kind) = budget.create := by
    rw [Fintype.sum_option]
    simp [createCost, allowance, Fin.sum_univ_succ, PqxdhDeploymentCompileSecrecy.wrapCost, PqxdhDeploymentInterface.Budget.cap]
  rw [bill] at total
  exact total

/-- The complete actual stopped ledger client reveals at most the original public live-read budget. -/
theorem ledger_reveals (crypto : Pqxdh.Crypto)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) .P) Value)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead work)
    (before : ClientState n source KemSK) :
    ((simulateQ (clientLedger crypto created credential policy refused serverKid bounds) work).run before).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK) .reveal) qRead := by
  have total := FinitePartitionQueryBounds.weighted_bound classify revealCost (allowance budget qRead)
    (clientLedger crypto created credential policy refused serverKid bounds) (Active (n := n) (source := source) (KemSK := KemSK) .reveal)
    work (classified budget qRead work bounded)
    (ledger_reveal_step crypto created credential policy refused serverKid bounds) before
  have bill : (∑ kind : Option (Fin 14), revealCost kind * allowance budget qRead kind) = qRead := by
    rw [Fintype.sum_option]
    simp [revealCost, allowance]
  rw [bill] at total
  exact total

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.low_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.low_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_create_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_create_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_reveal_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_reveal_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_creates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_creates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_reveals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_reveals

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_creates includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_create_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.original_step]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_reveals includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_reveal_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.read_step]
