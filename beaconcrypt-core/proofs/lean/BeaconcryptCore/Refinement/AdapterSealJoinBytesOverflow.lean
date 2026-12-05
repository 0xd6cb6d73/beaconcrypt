-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Refinement.AdapterSealJoinBytes
/-! The fixed-two source join rejects checked-length overflow before allocation. Its result and platform state are therefore independent of the private byte contents on that path. This complements the exact allocation/copy law for representable lengths. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Refinement.AdapterSealJoinBytesOverflow
open AdapterPublicWrapperRustT (RustT)
variable {m : Type → Type} [Monad m] [LawfulMonad m] {E : Type}

theorem checked_add_none (left right : Usize) (overflow : Usize.max < left.val + right.val) :
    core.num.Usize.checked_add left right = .ok .None := by
  obtain ⟨reply, returned, size⟩ := Transport.checked_add_exact left right
  have above : ¬ left.val + right.val ≤ UScalar.max .Usize := by simpa only [UScalar.max_USize_eq] using Nat.not_le.mpr overflow
  rw [ite_eq_right above] at size
  cases reply with
  | none => exact returned
  | some value => simp only [Transport.absLength] at size; cases size

/-- Checked overflow happens before reservation, so even an arbitrary stateful allocator is never called. -/
theorem join_run (allocation : alloc.vec.Vec U8 → Usize → m (RustM (core.result.Result Unit E)))
    (first second : Slice U8) (overflow : Usize.max < first.val.length + second.val.length) :
    (AdapterSealJoinBytes.join allocation first second).run = pure (.ok none) := by
  have addFirst := FrameCodecWriteBytes.checked_add_some 0#usize first.len first.len (by simp only [UScalar.ofNatCore_val_eq, Nat.zero_add])
  have addSecond := checked_add_none first.len second.len (by simpa only [Slice.len_val, Slice.length] using overflow)
  have indices := AdapterSealFixedParts.indices2 first second
  simp only [AdapterSealJoinBytes.join, AdapterSealJoinRequestExtraction.join,
    AdapterSealJoinRequestMonad.Lifted.index, AdapterSealJoinRequestMonad.Lifted.len,
    AdapterSealJoinRequestMonad.Lifted.checkedAdd, AdapterSealJoinRequestMonad.Lifted.branch,
    indices.1, indices.2, RustT.run_bind, RustT.run_liftRust, pure_bind,
    core.slice.Slice.len, rust_primitives.slice.slice_length, addFirst, addSecond,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    AdapterSealJoinRequestMonad.Lifted.fromResidual,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

/-- The pre-allocation overflow result retains the complete caller platform state exactly. -/
theorem shared_run {P : Type}
    (allocation : alloc.vec.Vec U8 → Usize → StateT P m (RustM (core.result.Result Unit E)))
    (first second : Slice U8) (overflow : Usize.max < first.val.length + second.val.length) (before : P) :
    ((AdapterSealJoinBytes.join allocation first second).run).run before = pure ((.ok none), before) := by
  rw [join_run allocation first second overflow]
  rfl

/-- info: 'BeaconcryptCore.Refinement.AdapterSealJoinBytesOverflow.checked_add_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Refinement.AdapterSealJoinBytesOverflow.checked_add_none
/-- info: 'BeaconcryptCore.Refinement.AdapterSealJoinBytesOverflow.join_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Refinement.AdapterSealJoinBytesOverflow.join_run
/-- info: 'BeaconcryptCore.Refinement.AdapterSealJoinBytesOverflow.shared_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Refinement.AdapterSealJoinBytesOverflow.shared_run

end BeaconcryptCore.Refinement.AdapterSealJoinBytesOverflow
