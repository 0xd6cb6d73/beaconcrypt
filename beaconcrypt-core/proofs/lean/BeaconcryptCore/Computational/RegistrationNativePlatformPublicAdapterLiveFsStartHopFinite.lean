-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopBound
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceStop
/-! Finite oracle response types give an internal finite structural bill for every fixed client AST. The chosen bill does not depend on a World or a stop schedule and requires no caller resource hypothesis. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
variable {ι : Type} {spec : OracleSpec ι} {Value : Type}

/-- A fixed finite-branching oracle computation has a finite total syntactic query bound. -/
theorem finite_query_bound [∀ t, Finite (spec.Range t)] (work : OracleComp spec Value) :
    ∃ bound, work.IsTotalQueryBound bound := by
  classical
  induction work using OracleComp.inductionOn with
  | pure value => exact ⟨0, by trivial⟩
  | query_bind query rest ih =>
      let := Fintype.ofFinite (spec.Range query)
      let bill : spec.Range query → Nat := fun reply => Classical.choose (ih reply)
      refine ⟨Finset.univ.sup bill + 1, ?_⟩
      rw [isTotalQueryBound_query_bind_iff]
      refine ⟨by omega, fun reply => ?_⟩
      simpa only [Nat.add_sub_cancel] using
        (Classical.choose_spec (ih reply)).mono
          (Finset.le_sup (s := Finset.univ) (f := bill) (Finset.mem_univ reply))

/-- The source's explicit stopped/value reply is finite without any collision or byte-injectivity hypothesis. -/
instance finiteReply : Finite RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.Reply := by
  apply Finite.of_injective (fun reply => match reply with
    | .stopped => (none : Option PqxdhSecretInputKdf.RootOutput)
    | .value value => some value)
  intro left right same
  cases left <;> cases right <;> simp_all

/-- Every answer of the original Cell-plus-coins AST is finite, including both refusal and value replies. -/
instance finiteCellRange (query : (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec +
    unifSpec).Domain) : Finite ((RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec +
      unifSpec).Range query) := by
  rcases query with query | query
  · cases query with
    | known _ => exact (inferInstance : Finite PqxdhFullSecretInputKdf.FullOutput)
    | step _ _ => exact (inferInstance : Finite PqxdhOrderedChainHybrids.Material)
    | reveal _ _ => exact finiteReply
    | revealRoot => exact finiteReply
  · exact (inferInstance : Finite (Fin (query + 1)))

/-- The least finite bill from the proved fixed-AST bound, not supplied by any caller. -/
noncomputable def intrinsicBill [∀ t, Finite (spec.Range t)] (work : OracleComp spec Value) : Nat :=
by
  classical
  exact Nat.find (finite_query_bound work)

/-- The named intrinsic bill is a genuine syntactic query bound. -/
theorem intrinsicBill_bound [∀ t, Finite (spec.Range t)] (work : OracleComp spec Value) :
    work.IsTotalQueryBound (intrinsicBill work) :=
by
  classical
  exact Nat.find_spec (finite_query_bound work)

/-- Any independently proved explicit cap bounds the intrinsic least bill. -/
theorem intrinsicBill_le [∀ t, Finite (spec.Range t)] (work : OracleComp spec Value)
    (cap : Nat) (bounded : work.IsTotalQueryBound cap) : intrinsicBill work ≤ cap :=
by
  classical
  exact Nat.find_min' (finite_query_bound work) bounded

/-- Every original World interpreter costs at most one coin call per syntactic cell-or-coin query. -/
theorem world_query_bound (source : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (query : (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + unifSpec).Domain) :
    ((RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl source world stop +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins) query).IsTotalQueryBound 1 := by
  rcases query with query | query
  · cases query <;> trivial
  · change IsTotalQueryBound (liftM (unifSpec.query query) : ProbComp (Fin (query + 1))) 1
    exact (isQueryBound_query_iff query 1 _ _).mpr Nat.zero_lt_one

/-- The same internally chosen structural bill bounds the unchanged work in every World and stop schedule. -/
theorem world_work_bound (source : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec +
      unifSpec) Value) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl source world stop +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins) work).IsTotalQueryBound
      (intrinsicBill work) :=
  (intrinsicBill_bound work).simulateQ_of_step (world_query_bound source world stop)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.finite_query_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.finite_query_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.finiteReply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.finiteReply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.finiteCellRange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.finiteCellRange

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.intrinsicBill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.intrinsicBill

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.intrinsicBill_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.intrinsicBill_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.world_query_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.world_query_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.world_work_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.world_work_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.intrinsicBill_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.intrinsicBill_le
