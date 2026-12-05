-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps
/-! Honest-root attempts originate only in the literal Accept and Finish source callbacks. Their combined allowance is derived from the original public per-command budget through parsing, Slice admission and the complete secrecy ledger, including every refused operation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets
variable {J Value : Type} {oracle : OracleSpec J}

/-- Two class allowances bound their union, including overlapping classes, on every possible reply continuation. -/
theorem union_bound (work : OracleComp oracle Value) (leftMark rightMark : oracle.Domain → Prop)
    [DecidablePred leftMark] [DecidablePred rightMark] (left right : Nat)
    (leftBound : work.IsQueryBoundP leftMark left) (rightBound : work.IsQueryBoundP rightMark right) :
    work.IsQueryBoundP (fun query => leftMark query ∨ rightMark query) (left + right) := by
  induction work using OracleComp.inductionOn generalizing left right with
  | pure value => trivial
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at leftBound rightBound ⊢
    refine ⟨?_, fun reply => ?_⟩
    · by_cases markedLeft : leftMark query <;> by_cases markedRight : rightMark query <;> simp_all
    · have rest := ih reply _ _ (leftBound.2 reply) (rightBound.2 reply)
      apply rest.mono
      by_cases markedLeft : leftMark query <;> by_cases markedRight : rightMark query <;> simp_all <;> omega


def TypedAgreement (query : RegistrationNativeRawAdapter.TypedSpec.Domain) : Prop :=
  RegistrationNativeRawAdapter.kind query = 3 ∨ RegistrationNativeRawAdapter.kind query = 5
instance : DecidablePred TypedAgreement := fun _ => inferInstanceAs (Decidable (_ ∨ _))

def CoreAgreement (query : RegistrationNativeInterface.Spec.Domain) : Prop :=
  RegistrationNativeLedgerCaps.coreKind query = 3 ∨ RegistrationNativeLedgerCaps.coreKind query = 5
instance : DecidablePred CoreAgreement := fun _ => inferInstanceAs (Decidable (_ ∨ _))

def LowAgreement (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) : Prop :=
  CoreAgreement (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query)
instance : DecidablePred LowAgreement := fun _ => inferInstanceAs (Decidable (CoreAgreement _))

variable {n : Nat} {I KemSK E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- Only the actual Accept and corrected Finish callback trees can reach an honest root; all literal source callbacks contribute zero. -/
theorem typed_roots (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire query).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (KemSK := KemSK)) (if TypedAgreement query then 1 else 0) := by
  cases query with
  | inl coin => exact RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.literal_zero _ _
  | inr command =>
    cases command with
    | accept packet => exact RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.typedAccept_roots checks packet
    | finish index packet => exact RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.beacon_bound setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) index packet
    | _ => exact RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.literal_zero _ _


private theorem raw_agreement (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeInterface.Spec.Domain) :
    (RegistrationNativeRawAdapter.adapter wire query).IsQueryBoundP TypedAgreement (if CoreAgreement query then 1 else 0) := by
  have both := union_bound (RegistrationNativeRawAdapter.adapter wire query)
    (fun query => RegistrationNativeRawAdapter.kind query = 3) (fun query => RegistrationNativeRawAdapter.kind query = 5)
    _ _ (RegistrationNativeRawAdapter.query_bound wire query 3) (RegistrationNativeRawAdapter.query_bound wire query 5)
  have allowance : (if RegistrationNativeLedgerCaps.coreKind query = 3 then 1 else 0) +
      (if RegistrationNativeLedgerCaps.coreKind query = 5 then 1 else 0) = if CoreAgreement query then 1 else 0 := by
    by_cases accept : RegistrationNativeLedgerCaps.coreKind query = 3 <;>
      by_cases finish : RegistrationNativeLedgerCaps.coreKind query = 5 <;> simp_all [CoreAgreement]
  rw [allowance] at both
  exact (isQueryBoundP_congr_pred (fun _ => Iff.rfl)).mp both

private theorem raw_roots (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeInterface.Spec.Domain) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire)
      (RegistrationNativeRawAdapter.adapter wire query)).IsQueryBoundP
        (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (KemSK := KemSK)) (if CoreAgreement query then 1 else 0) :=
  RawCtxSourceOpen.simulate_bound _ TypedAgreement _ _ _ (raw_agreement wire query) (typed_roots setup checks wire)

/-- Actual raw parsing and Slice admission preserve the exact Accept-or-Finish root allowance; every other low callback contributes zero. -/
theorem low_roots (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks query).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (KemSK := KemSK)) (if LowAgreement query then 1 else 0) := by
  rcases query with query | query
  · cases query <;> simpa only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter,
      simulateQ_spec_query, LowAgreement, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore] using raw_roots setup checks RegistrationNativeConcreteCodec.wire _
  · cases query <;> simpa only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query, LowAgreement,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery] using raw_roots setup checks RegistrationNativeConcreteCodec.wire _

private theorem lower_step (selected : RegistrationNativeInterface.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower selected).IsQueryBoundP LowAgreement
      (if CoreAgreement selected then 1 else 0) := by
  rcases selected with coin | command
  · simp [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery,
      LowAgreement, CoreAgreement, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore, RegistrationNativeLedgerCaps.coreKind,
      RegistrationNativeInterface.eraseCore, PqxdhDeploymentCompileBudget.commandKind, isQueryBoundP_query_iff]
  · cases command <;> simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
    all_goals repeat first
      | split
      | simp_all [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, LowAgreement, CoreAgreement,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
      RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeLedgerCaps.coreKind,
      RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
      PqxdhDeploymentCompileBudget.commandKind, isQueryBoundP_query_iff]



/-- The complete ordinary public source compiler derives an Accept+Finish allowance from the original classwise budget, retaining every test/fresh command and all refused admissions. -/
theorem public_agreements {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (budget : PqxdhDeploymentInterface.Budget)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget work) :
    (RegistrationNativePlatformPublicAdapterLedgerCompile.program crypto codec serverKeyId bounds mode work).IsQueryBoundP
      LowAgreement (budget.accept + budget.finish) := by
  have accepted := RegistrationNativeLedgerCaps.wrap_bound crypto codec serverKeyId bounds mode
    (RegistrationNativePlatformPublicAdapterInterface.compile mode work) budget
    (RegistrationNativePlatformPublicAdapterInterface.compile_bound mode budget work bounded) 3
  have finished := RegistrationNativeLedgerCaps.wrap_bound crypto codec serverKeyId bounds mode
    (RegistrationNativePlatformPublicAdapterInterface.compile mode work) budget
    (RegistrationNativePlatformPublicAdapterInterface.compile_bound mode budget work bounded) 5
  have acceptBill : (∑ full : Fin 14, PqxdhDeploymentCompileSecrecy.wrapCost bounds 3 full * budget.cap full) = budget.accept := by
    simp [Fin.sum_univ_succ, PqxdhDeploymentCompileSecrecy.wrapCost, PqxdhDeploymentInterface.Budget.cap]
  have finishBill : (∑ full : Fin 14, PqxdhDeploymentCompileSecrecy.wrapCost bounds 5 full * budget.cap full) = budget.finish := by
    simp [Fin.sum_univ_succ, PqxdhDeploymentCompileSecrecy.wrapCost, PqxdhDeploymentInterface.Budget.cap]
  have native := union_bound _ (fun query => RegistrationNativeLedgerCaps.coreKind query = 3)
    (fun query => RegistrationNativeLedgerCaps.coreKind query = 5) budget.accept budget.finish
    (by simpa only [acceptBill] using accepted) (by simpa only [finishBill] using finished)
  unfold RegistrationNativePlatformPublicAdapterLedgerCompile.program
  apply RawCtxSourceOpen.simulate_bound _ CoreAgreement _ _ _ _ lower_step
  exact (isQueryBoundP_congr_pred (fun _ => Iff.rfl)).mp native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.union_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.union_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.typed_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.typed_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.low_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.low_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.public_agreements' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.public_agreements

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets
