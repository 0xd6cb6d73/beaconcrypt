-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCaps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLedgerCompile
/-! The actual Slice-admitting public compiler derives the archival client's indexed creation allowance and zero KEM-secret-reveal bill. Classical archival reads and post HMAC/hash/coin work consume no private KEM capability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeKemBeaconFootprint (Kind)
open RegistrationNativePlatformPublicAdapterArchivalKemCaps (predicate typed_bound)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev LowSpec := RegistrationNativePlatformPublicAdapterLowSpec.Spec

def Creates (selected : LowSpec.Domain) : Prop :=
  RegistrationNativeLedgerCaps.coreKind (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery selected) = 1
instance (selected : LowSpec.Domain) : Decidable (Creates selected) := inferInstanceAs (Decidable (_ = _))
def Active (kind : Kind) (selected : LowSpec.Domain) : Prop := kind = .create ∧ Creates selected
instance (kind : Kind) (selected : LowSpec.Domain) : Decidable (Active kind selected) := inferInstanceAs (Decidable (_ ∧ _))

private theorem raw_step (setup : Setup base KemSK) (checks : Checks) (kind : Kind)
    (selected : RegistrationNativeInterface.Spec.Domain) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler (n := n) (source := source) (E := E)
      setup checks RegistrationNativeConcreteCodec.wire) (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire selected)).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind)
      (if kind = .create ∧ RegistrationNativeLedgerCaps.coreKind selected = 1 then 1 else 0) := by
  by_cases creating : kind = .create
  · subst kind
    apply typed_bound setup checks RegistrationNativeConcreteCodec.wire .create
    simpa only [true_and] using
      RegistrationNativeRawAdapter.query_bound RegistrationNativeConcreteCodec.wire
        selected 1
  · simp only [creating, false_and, ite_false]
    apply typed_bound setup checks RegistrationNativeConcreteCodec.wire kind
    simpa only [creating, false_and] using isQueryBoundP_false
      (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire
        selected) 0


/-- Each current low callback retains its same concrete indexed creation/reveal allowance through parsing and ordinary KEM compilation. -/
theorem low_step (setup : Setup base KemSK) (checks : Checks) (kind : Kind) (selected : LowSpec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalKemSource.free (n := n) (source := source) (E := E)
      (setup := setup) (checks := checks) selected).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind)
      (if Active kind selected then 1 else 0) := by
  rcases selected with selected | selected
  · cases selected <;> simpa only [RegistrationNativePlatformPublicAdapterArchivalKemSource.free,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter,
      simulateQ_spec_query, Active, Creates, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore] using raw_step setup checks kind _
  · cases selected <;> simpa only [RegistrationNativePlatformPublicAdapterArchivalKemSource.free,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query, Active, Creates,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery] using raw_step setup checks kind _

private theorem lower_step (selected : RegistrationNativeInterface.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower selected).IsQueryBoundP Creates
      (if RegistrationNativeLedgerCaps.coreKind selected = 1 then 1 else 0) := by
  rcases selected with coin | command
  · simp [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery,
      Creates, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore, RegistrationNativeLedgerCaps.coreKind,
      RegistrationNativeInterface.eraseCore, PqxdhDeploymentCompileBudget.commandKind, isQueryBoundP_query_iff]
  · cases command <;> simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
    all_goals repeat first
      | split
      | simp_all [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, Creates,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
      RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeLedgerCaps.coreKind,
      RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
      PqxdhDeploymentCompileBudget.commandKind, isQueryBoundP_query_iff]

/-- The actual source secrecy ledger derives its create allowance from the original public per-command budget, retaining refused oversized sends. -/
theorem public_creates {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (budget : PqxdhDeploymentInterface.Budget)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget work) :
    (RegistrationNativePlatformPublicAdapterLedgerCompile.program crypto codec serverKeyId bounds mode work).IsQueryBoundP
      Creates budget.create := by
  have native := RegistrationNativeLedgerCaps.wrap_bound crypto codec serverKeyId bounds mode
    (RegistrationNativePlatformPublicAdapterInterface.compile mode work) budget
    (RegistrationNativePlatformPublicAdapterInterface.compile_bound mode budget work bounded) 1
  have bill : (∑ full : Fin 14, PqxdhDeploymentCompileSecrecy.wrapCost bounds 1 full * budget.cap full) = budget.create := by
    simp [Fin.sum_univ_succ, PqxdhDeploymentCompileSecrecy.wrapCost, PqxdhDeploymentInterface.Budget.cap]
  unfold RegistrationNativePlatformPublicAdapterLedgerCompile.program
  exact RawCtxSourceOpen.simulate_bound _ (fun selected => RegistrationNativeLedgerCaps.coreKind selected = 1)
    Creates _ budget.create (by simpa only [bill] using native) lower_step

/-- An arbitrary low-source continuation preserves the same concrete private KEM allowance. -/
theorem low_bound (setup : Setup base KemSK) (checks : Checks) (kind : Kind) (work : OracleComp LowSpec Value)
    (cap : Nat) (bounded : work.IsQueryBoundP (Active kind) cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.free (n := n) (source := source) (E := E)
      (setup := setup) (checks := checks)) work).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) cap :=
  RawCtxSourceOpen.simulate_bound _ (Active kind) _ _ cap bounded (low_step setup checks kind)

private theorem get_zero (kind : Kind) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (E := E))
      (RegistrationNativeKemServerInterface.get (n := n) (mlSource := source) (KemSK := KemSK))).IsQueryBoundP
        (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  apply RegistrationNativePlatformPublicAdapterArchivalKemCaps.old_bound kind _ 0
  simp [RegistrationNativeKemServerInterface.get, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]

/-- Capturing the exact before/after classical fields at a source boundary adds no indexed KEM capability. -/
theorem annotated_step (setup : Setup base KemSK) (checks : Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (kind : Kind) (selected : LowSpec.Domain)
    (past : RegistrationNativePlatformPublicAdapterArchivalCapture.Archive) :
    ((RegistrationNativePlatformPublicAdapterArchivalKemArchive.annotated (n := n) (source := source) (E := E)
      (setup := setup) (checks := checks) created selected).run past).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind)
      (if Active kind selected then 1 else 0) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalKemArchive.annotated StateT.run
  rw [← Nat.zero_add (if Active kind selected then 1 else 0)]
  apply isQueryBoundP_bind (m := if Active kind selected then 1 else 0) (get_zero kind)
  intro before _reached
  apply isQueryBoundP_bind (m := 0) (low_step setup checks kind selected)
  intro reply _reached
  exact isQueryBoundP_bind (get_zero kind) (fun after _ => isQueryBoundP_pure _ _ 0)

/-- Every adaptive exact archival continuation retains its source-derived private KEM allowance. -/
theorem annotated_bound (setup : Setup base KemSK) (checks : Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (kind : Kind) (work : OracleComp LowSpec Value)
    (cap : Nat) (bounded : work.IsQueryBoundP (Active kind) cap)
    (past : RegistrationNativePlatformPublicAdapterArchivalCapture.Archive) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemArchive.annotated (n := n) (source := source) (E := E)
      (setup := setup) (checks := checks) created) work).run past).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) cap := by
  apply bounded.simulateQ_run_of_step
  · intro selected counted current
    simpa only [ite_eq_left counted] using annotated_step setup checks created kind selected current
  · intro selected free current
    simpa only [ite_eq_right free] using annotated_step setup checks created kind selected current

/-- Exact archival accumulation and arbitrary adaptive post queries add no indexed KEM capability to the first phase. -/
theorem client_bound (setup : Setup base KemSK) (checks : Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (kind : Kind)
    (initial : RegistrationNativeKemServerState.State n source) (past : RegistrationNativePlatformPublicAdapterArchivalCapture.Archive)
    (first : OracleComp LowSpec Value)
    (after : RustM Value → RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (cap : Nat) (bounded : first.IsQueryBoundP (Active kind) cap) :
    (RegistrationNativePlatformPublicAdapterArchivalKemExecution.client (E := E) (setup := setup) (checks := checks)
      created initial past first after).IsQueryBoundP
        (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) cap := by
  unfold RegistrationNativePlatformPublicAdapterArchivalKemExecution.client
  have firstBound := annotated_bound (n := n) (source := source) (E := E) setup checks created kind first cap bounded past
  simpa only [Nat.add_zero] using isQueryBoundP_bind firstBound (fun result _reached =>
    isQueryBoundP_bind (get_zero kind) (fun terminal _reached =>
      RegistrationNativePlatformPublicAdapterArchivalKemCaps.post_zero setup kind _))

/-- The actual bounded public source program derives both private KEM bills for the complete archival first/reveal/post client, without a supplied whole-client certificate. -/
theorem public_client_bills {Reader Response : Type} (setup : Setup base KemSK) (checks : Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (budget : PqxdhDeploymentInterface.Budget)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget work)
    (initial : RegistrationNativeKemServerState.State n source) (past : RegistrationNativePlatformPublicAdapterArchivalCapture.Archive)
    (after : RustM (Value × RegistrationNativeLedger.State) → RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool) :
    let first := RegistrationNativePlatformPublicAdapterLedgerCompile.program setup.source.crypto codec serverKeyId bounds mode work
    let client := RegistrationNativePlatformPublicAdapterArchivalKemExecution.client (E := E)
      (setup := setup) (checks := checks) created initial past first after
    client.IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .create) budget.create ∧
      client.IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .reveal) 0 := by
  dsimp only
  constructor
  · apply client_bound setup checks created .create
    apply (isQueryBoundP_congr_pred (p := Creates) (p' := Active .create) (fun selected => by simp [Active])).mp
    exact public_creates setup.source.crypto codec serverKeyId bounds mode work budget bounded
  · apply client_bound setup checks created .reveal
    apply (isQueryBoundP_congr_pred (p := fun _ => False) (p' := Active .reveal) (fun selected => by simp [Active])).mp
    exact isQueryBoundP_false
      (RegistrationNativePlatformPublicAdapterLedgerCompile.program setup.source.crypto codec serverKeyId bounds mode work) 0

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.low_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.low_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.public_creates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.public_creates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.low_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.low_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.annotated_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.annotated_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.annotated_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.annotated_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.client_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.client_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.public_client_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.public_client_bills
