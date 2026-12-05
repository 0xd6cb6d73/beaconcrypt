-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsPublic
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsCandidateTransport

/-! Named public CTX bills and the original adaptive LiveRespects transfer. Every actual client step cost and plaintext fit is supplied internally; reads have no CTX-class work. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- The unchanged public probe-free hash allowance, including the original read allowance. -/
def qHashRun (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat) : Nat :=
  1 + budget.create + 4 * budget.bundle + 4 * budget.accept + 20 * budget.build + 4 * budget.finish +
    2 * budget.hash + budget.sends + budget.receives + 6 * qRead

/-- Probing adds the original candidate allowance to the probe-free hash bill. -/
noncomputable def qHash (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat) : Nat :=
  qHashRun budget qRead + RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead

/-- Actual record sends and the first Build payload each contribute at most one selected seal. -/
def qSeal (budget : PqxdhDeploymentInterface.Budget) : Nat := budget.sends + budget.build

/-- Actual record receives and Finish contribute the raw-opening allowance. -/
def qRaw (budget : PqxdhDeploymentInterface.Budget) : Nat := budget.receives + budget.finish

/-- Each entered selected plaintext fits the original public cap. -/
def qBytes (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget) : Nat :=
  qSeal budget * RegistrationNativePlaintextPredicates.payloadCap bounds

/-- The exact internally proved fourteen-class weighted bill before conservative public comparison. -/
def publicBill (kind : QueryClass) (budget : PqxdhDeploymentInterface.Budget) : Nat :=
  ∑ index, publicCost kind index * budget.cap index

private theorem public_cost_at (kind : QueryClass) (index : Fin 14) :
    publicCost kind index = ![0, 0,
      (match kind with | .hash => 1 | _ => 0), (match kind with | .hash => 1 | _ => 0),
      (match kind with | .hash => 3 | .seal => 1 | .raw => 0),
      (match kind with | .hash => 4 | .seal => 0 | .raw => 1), 0,
      (match kind with | .hash => 1 | _ => 0), (match kind with | .raw => 0 | _ => 1), openingCost kind,
      (match kind with | .raw => 0 | _ => 1), openingCost kind,
      (match kind with | .raw => 0 | _ => 1), (match kind with | .raw => 0 | _ => 1)] index := by
  fin_cases index <;> rfl

/-- The exact hash work is below the specified public sum, without a residual or hidden coin allowance. -/
theorem bill_hash_le (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat) :
    publicBill .hash budget ≤ qHashRun budget qRead := by
  simp [publicBill, Fin.sum_univ_succ, public_cost_at, PqxdhDeploymentInterface.Budget.cap,
    qHashRun, PqxdhDeploymentInterface.Budget.sends, PqxdhDeploymentInterface.Budget.receives, openingCost]
  omega

/-- Aggregate ONEchosen Test/Fresh sends give the exact selected-seal bill. -/
theorem bill_seal_eq (budget : PqxdhDeploymentInterface.Budget) : publicBill .seal budget = qSeal budget := by
  simp [publicBill, Fin.sum_univ_succ, public_cost_at, PqxdhDeploymentInterface.Budget.cap,
    qSeal, PqxdhDeploymentInterface.Budget.sends, openingCost]
  omega

/-- The actual Finish payload opening and record receives give the exact raw bill. -/
theorem bill_raw_eq (budget : PqxdhDeploymentInterface.Budget) : publicBill .raw budget = qRaw budget := by
  simp [publicBill, Fin.sum_univ_succ, public_cost_at, PqxdhDeploymentInterface.Budget.cap,
    qRaw, PqxdhDeploymentInterface.Budget.receives, openingCost]
  omega

/-- Original public query classes are active; reads require no source cap for these resources. -/
def clientClass : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain ⊕
    RegistrationNativePlatformPublicAdapterLiveDisclosure.Request → Option (Fin 14)
  | .inl query => some (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))
  | .inr _ => none

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E A : Type} {base : OracleSpec I}
variable {budget : PqxdhDeploymentInterface.Budget}
variable [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]

/-- The original all-state client and Word service realize the public weighted bill for every adaptive program satisfying LiveRespects. -/
theorem client_program_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
    (qRead : Nat) (respects : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead work)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (word : State n source P KemSK) :
    ((simulateQ (Component.wordQueries cfg rootIndex target)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastOf crypto serverKid bounds refused) work).run before)).run word).IsQueryBoundP
      (servicePredicate kind) (publicBill kind budget) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run, isQueryBoundP_map_iff]
  apply partial_weighted_bound clientClass (publicCost kind) budget.cap
    (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastOf crypto serverKid bounds refused)
      (Component.wordQueries cfg rootIndex target)) (servicePredicate kind) work
  · intro index
    apply (isQueryBoundP_congr_pred (p' := fun query => RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind index query = true) ?_).mpr
      (respects.1 index)
    intro query
    cases query <;> simp [clientClass, RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind]
  · intro query current
    rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
    apply (isQueryBoundP_map_iff _ _ _).mpr
    have actual := ledgerG_class kind cfg rootIndex target lastOf crypto serverKid bounds refused query current.1 current.2
    cases query <;> exact actual

/-- No separate size or execution-path promise is needed for the adaptive original client plaintext fit. -/
theorem client_program_fits
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (word : State n source P KemSK) :
    ((simulateQ (Component.wordQueries cfg rootIndex target)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG lastOf crypto serverKid bounds refused) work).run before)).run word).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) :=
  word_program_fits cfg rootIndex target _ word

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHashRun' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHashRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHash' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qSeal' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qRaw' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qRaw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qBytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qBytes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.publicBill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.publicBill

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bill_hash_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bill_hash_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bill_seal_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bill_seal_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bill_raw_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bill_raw_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.clientClass' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.clientClass

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.client_program_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.client_program_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.client_program_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.client_program_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHashRun includes [
  BeaconcryptCore.Computational.PqxdhDeploymentInterface.Budget.sends,
  BeaconcryptCore.Computational.PqxdhDeploymentInterface.Budget.receives]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHash includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHashRun,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qSeal includes [
  BeaconcryptCore.Computational.PqxdhDeploymentInterface.Budget.sends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qRaw includes [
  BeaconcryptCore.Computational.PqxdhDeploymentInterface.Budget.receives]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qBytes includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qSeal,
  BeaconcryptCore.Computational.RegistrationNativePlaintextPredicates.payloadCap]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.publicBill includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.publicCost,
  BeaconcryptCore.Computational.PqxdhDeploymentInterface.Budget.cap]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bill_hash_le includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.publicBill]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bill_seal_eq includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.publicBill]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bill_raw_eq includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.publicBill]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.clientClass includes [
  BeaconcryptCore.Computational.RegistrationNativeInterface.queryClass]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.client_program_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.partial_weighted_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.ledgerG_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.client_program_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.word_program_fits]
