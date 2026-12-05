-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory
/-! Cuts of the actual callback snapshot data retain that same selected source state and all supported preceding and subsequent calls. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts
open RegistrationNativeInterface (Entry FullSpec)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory (Step entry Executed)
variable {S : Type}
/-- An original transcript position selects its literal recorded state snapshot, rather than another existential source path. -/
theorem split (implementation : QueryImpl FullSpec (StateT S ProbComp))
    {before after : S} {steps : List (Step S)} (actual : Executed implementation before steps after)
    (pre : List Entry) (selected : Entry) (post : List Entry)
    (recorded : steps.map entry = pre ++ selected :: post) :
    ∃ left chosen right, steps = left ++ chosen :: right ∧ left.map entry = pre ∧ entry chosen = selected ∧
      right.map entry = post ∧ Executed implementation before left chosen.before ∧
      (chosen.reply, chosen.after) ∈ support ((implementation chosen.query).run chosen.before) ∧
      Executed implementation chosen.after right after := by
  induction pre generalizing before steps with
  | nil =>
    cases actual with
    | nil current => simp at recorded
    | cons step tail current called later =>
      simp only [List.map_cons, List.nil_append, List.cons.injEq] at recorded
      exact ⟨[], step, tail, rfl, rfl, recorded.1, recorded.2, .nil step.before, called, later⟩
  | cons head rest ih =>
    cases actual with
    | nil current => simp at recorded
    | cons step tail current called later =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at recorded
      obtain ⟨left, chosen, right, same, prefixEq, picked, suffix, prior, selectedCall, following⟩ := ih later recorded.2
      exact ⟨step :: left, chosen, right, congrArg (List.cons step) same,
        by simp only [List.map_cons, prefixEq, recorded.1], picked, suffix,
        .cons step left chosen.before called prior, selectedCall, following⟩
/-- Cutting the recorded data list retains exactly the selected snapshot's states and supported callback. -/
theorem split_steps (implementation : QueryImpl FullSpec (StateT S ProbComp))
    {before after : S} {steps : List (Step S)} (actual : Executed implementation before steps after)
    (left : List (Step S)) (chosen : Step S) (right : List (Step S))
    (recorded : steps = left ++ chosen :: right) :
    Executed implementation before left chosen.before ∧
      (chosen.reply, chosen.after) ∈ support ((implementation chosen.query).run chosen.before) ∧
      Executed implementation chosen.after right after := by
  induction left generalizing before steps with
  | nil =>
    simp only [List.nil_append] at recorded
    subst steps
    cases actual with
    | cons step tail current called later => exact ⟨.nil chosen.before, called, later⟩
  | cons head rest ih =>
    cases actual with
    | nil current => simp at recorded
    | cons step tail current called later =>
      simp only [List.cons_append, List.cons.injEq] at recorded
      obtain ⟨rfl, tailEq⟩ := recorded
      obtain ⟨prior, selectedCall, following⟩ := ih later tailEq
      exact ⟨.cons step rest chosen.before called prior, selectedCall, following⟩

/-- Every member of the recorded data has its same-run prefix and suffix with that exact snapshot's source states. -/
theorem member_cut (implementation : QueryImpl FullSpec (StateT S ProbComp))
    {before after : S} {steps : List (Step S)} (actual : Executed implementation before steps after)
    (chosen : Step S) (member : chosen ∈ steps) :
    ∃ left right, steps = left ++ chosen :: right ∧ Executed implementation before left chosen.before ∧
      (chosen.reply, chosen.after) ∈ support ((implementation chosen.query).run chosen.before) ∧
      Executed implementation chosen.after right after := by
  obtain ⟨left, right, recorded, _first⟩ := List.eq_append_cons_of_mem member
  exact ⟨left, right, recorded, split_steps implementation actual left chosen right recorded⟩

#guard_full_output_values split includes [Executed.cons]
#guard_full_output_values split_steps includes [Executed.cons]
#guard_full_output_values member_cut includes [split_steps]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts.split' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts.split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts.split_steps' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts.split_steps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts.member_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts.member_cut
