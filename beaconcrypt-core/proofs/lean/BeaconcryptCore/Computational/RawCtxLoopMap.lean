import BeaconcryptCore.Refinement.RatchetControl

/-!
Generic laws for the extracted Rust loop combinator and the receive-slot compaction loop. A loop commutes with a map of its loop state when its body does and every continuing step decreases a natural measure; the compaction loop consumes one unit of its remaining count per continuing step. These are operational facts about the extracted source, used to show that compaction commutes with material and chain interpretations, and they add no assumption.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.control
set_option autoImplicit false
namespace BeaconcryptCore.Computational.RawCtxLoopMap

/-- One unfolding of the generic Rust loop combinator. -/
theorem loop_unfold {α β : Type} (body : α → RustM (ControlFlow α β)) (x : α) :
    Std.loop body x = (body x >>= fun r =>
      match r with
      | ControlFlow.cont y => Std.loop body y
      | ControlFlow.done v => ok v) := by
  conv_lhs => rw [Std.loop]
  cases body x <;> rfl

/-- Map the continuing and finished states of one loop step. -/
def mapFlow {α α' β β' : Type} (f : α → α') (g : β → β') : ControlFlow α β → ControlFlow α' β'
  | ControlFlow.cont y => ControlFlow.cont (f y)
  | ControlFlow.done v => ControlFlow.done (g v)

/-- A Rust loop commutes with a map of its loop state when its body does and every continuing step decreases a natural measure. -/
theorem loop_map {α α' β β' : Type} (body : α → RustM (ControlFlow α β))
    (body' : α' → RustM (ControlFlow α' β')) (f : α → α') (g : β → β') (measure : α → Nat)
    (commute : ∀ x, body' (f x) = mapFlow f g <$> body x)
    (decrease : ∀ x y, body x = ok (ControlFlow.cont y) → measure y < measure x) (x : α) :
    Std.loop body' (f x) = g <$> Std.loop body x := by
  induction h : measure x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [loop_unfold body', loop_unfold body, commute]
    cases hb : body x with
    | ok r =>
      cases r with
      | cont y =>
        simp only [bind_tc_ok, mapFlow]
        change Std.loop body' (f y) = g <$> Std.loop body y
        exact ih (measure y) (h ▸ decrease x y hb) y rfl
      | done v => rfl
    | fail e => rfl
    | div => rfl

/-- A successful bind into a pair-pattern continuation that always succeeds returns a value built from some pair. -/
theorem bind_pair_ok {A B Y : Type} (m : RustM (A × B)) (k : A → B → Y) (v : Y)
    (h : (m >>= fun p => match p with | (a, b) => ok (k a b)) = ok v) : ∃ a b, v = k a b := by
  cases m with
  | ok p =>
    obtain ⟨a, b⟩ := p
    exact ⟨a, b, (RustM.ok.inj h).symm⟩
  | fail e => cases h
  | div => cases h

/-- A bind into a pair-pattern continuation that never succeeds cannot return a value. -/
theorem bind_pair_stuck {A B Y : Type} (m : RustM (A × B)) (stuck : RustM Y) (v : Y)
    (hstuck : ∀ w, stuck ≠ ok w)
    (h : (m >>= fun p => match p with | (_, _) => stuck) = ok v) : False := by
  cases m with
  | ok p => exact hstuck v h
  | fail e => cases h
  | div => cases h

/-- Every continuing step of the compaction loop consumes one unit of its remaining count. -/
theorem compact_body_decrease {SendChain ReceiveChain Material : Type}
    (sources : Std.Array Std.U8 50#usize) (state : RefinedRatchet SendChain ReceiveChain Material)
    (compacted : Std.Array (core.option.Option (CachedReceiveKey Material)) 50#usize)
    (slot left : Std.U8) (y : RefinedRatchet SendChain ReceiveChain Material ×
      Std.Array (core.option.Option (CachedReceiveKey Material)) 50#usize × Std.U8 × Std.U8)
    (h : compact_receive_slots_loop.body sources state compacted slot left = ok (ControlFlow.cont y)) :
    y.2.2.2.val < left.val := by
  by_cases active : left > 0#u8
  · obtain ⟨left', hleft, hvalue⟩ := uscalar_sub_eq_ok left 1#u8 (by scalar_tac)
    simp only [compact_receive_slots_loop.body, active, ite_true, hleft, lift, capacity_eq_ok,
      bind_tc_ok] at h
    cases hs : slot + 1#u8 with
    | ok slot' =>
      simp only [hs, bind_tc_ok] at h
      obtain ⟨a, b, hv⟩ := bind_pair_ok _ (fun a b => ControlFlow.cont (a, b, slot', left')) _ h
      have same := ControlFlow.cont.inj hv
      subst same
      simp only
      scalar_tac
    | fail e =>
      simp only [hs] at h
      exact (bind_pair_stuck _ (fail e) _ (fun _ stuck => by cases stuck) h).elim
    | div =>
      simp only [hs] at h
      exact (bind_pair_stuck _ div _ (fun _ stuck => by cases stuck) h).elim
  · simp [compact_receive_slots_loop.body, active] at h

end BeaconcryptCore.Computational.RawCtxLoopMap

/-- info: 'BeaconcryptCore.Computational.RawCtxLoopMap.loop_unfold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RawCtxLoopMap.loop_unfold

/-- info: 'BeaconcryptCore.Computational.RawCtxLoopMap.loop_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RawCtxLoopMap.loop_map

/-- info: 'BeaconcryptCore.Computational.RawCtxLoopMap.bind_pair_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RawCtxLoopMap.bind_pair_ok

/-- info: 'BeaconcryptCore.Computational.RawCtxLoopMap.bind_pair_stuck' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RawCtxLoopMap.bind_pair_stuck

/-- info: 'BeaconcryptCore.Computational.RawCtxLoopMap.compact_body_decrease' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RawCtxLoopMap.compact_body_decrease
