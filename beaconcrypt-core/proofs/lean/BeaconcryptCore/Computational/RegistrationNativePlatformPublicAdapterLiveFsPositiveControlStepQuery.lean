-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlDriverStep
/-! A mapped ordinary agreement query retains a genuine supported callback result and its complete reached state. This local composition interface discharges actual phase continuations from actual callback laws without adding a whole-driver success condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)

private theorem mapped_run {A B C S Value : Type}
    {first : OracleSpec A} {second : OracleSpec B} {last : OracleSpec C}
    (inner : QueryImpl first (OracleComp second))
    (outer : QueryImpl second (StateT S (OracleComp last))) (base : QueryImpl last ProbComp)
    (query : first.Domain) (f : first.Range query → Value) (before : S) :
    simulateQ base ((simulateQ outer (simulateQ inner
      (f <$> (first.query query : OracleComp first (first.Range query))))).run before) =
      Prod.map f id <$> simulateQ base ((simulateQ outer (inner query)).run before) := by
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rfl

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]

/-- Every supported mapped ordinary query comes from the same actual callback and complete reached state. -/
theorem mapped_old_support (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain)
    {Value : Type} (f : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range query → Value)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
        RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
      ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge exposed index)
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift
          (f <$> (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query query :
            OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec
              (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range query))))).run before))) :
    ∃ actual, actual ∈ support (simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
          RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
        ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge exposed query).run before.2)) ∧
      result = (f actual.1, (before.1, actual.2)) := by
  have normalized := mapped_run RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift
    (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge exposed index)
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins) query f before
  have mappedSupported := (congrArg (fun work => result ∈ support work) normalized).mp supported
  obtain ⟨observed, observedMember, same⟩ := OracleComp.mem_support_map_peel _ _ mappedSupported
  have reachedSupported := (congrArg (fun work => observed ∈ support work)
    (server_old_query_world_run cfg exposed index world stop query before)).mp observedMember
  obtain ⟨actual, actualMember, observedEq⟩ := OracleComp.mem_support_map_peel _ _ reachedSupported
  exact ⟨actual, actualMember, same.trans (congrArg (Prod.map f id) observedEq)⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.mapped_old_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.mapped_old_support
