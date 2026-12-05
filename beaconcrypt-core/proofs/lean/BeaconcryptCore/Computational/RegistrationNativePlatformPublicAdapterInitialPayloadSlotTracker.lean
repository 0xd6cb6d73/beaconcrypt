-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
/-! A private trusted marker identifies the current admitted challenge callback. The tracker records only an actually returned masked hidden slot while that callback is active. It never chooses a target or changes any callback. Its selected option is persistent, including across later failures/refusals, and may remain None when Build never reaches a hidden demand. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice Reference)
variable {n : Nat} {S KemSK A ι : Type} {base : OracleSpec.{0, 0} ι}

structure Tracker (n : Nat) where
  active : Bool := false
  selected : Option (Slot n) := none

abbrev Original (n : Nat) (KemSK : Type) := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK
abbrev Spec (n : Nat) (KemSK : Type) := Original n KemSK + (Bool →ₒ Unit)

def capture (answer : Option (Choice n)) (before : Tracker n) : Tracker n :=
  match before.selected with
  | some _ => before
  | none => if before.active then match answer with
      | some (.hidden reference) => { before with selected := some reference.slot }
      | _ => before
    else before

def annotate (query : (Original n KemSK).Domain) (answer : (Original n KemSK).Range query) (before : Tracker n) : Tracker n :=
  match query with
  | .inl (.inr _) => capture answer before
  | _ => before

def handler (lower : QueryImpl (Original n KemSK) (StateT S (OracleComp base))) :
    QueryImpl (Spec n KemSK) (StateT (S × Tracker n) (OracleComp base))
  | .inl query => fun before =>
      (fun result => (result.1, (result.2, annotate query result.1 before.2))) <$> (lower query).run before.1
  | .inr active => fun before => pure ((), (before.1, { before.2 with active := active }))

def untracked (lower : QueryImpl (Original n KemSK) (StateT S (OracleComp base))) :
    QueryImpl (Spec n KemSK) (StateT S (OracleComp base))
  | .inl query => lower query
  | .inr _ => pure ()

/-- Tracking does not alter a source reply or its complete actual state, regardless of tracker contents. -/
theorem query_erases (lower : QueryImpl (Original n KemSK) (StateT S (OracleComp base)))
    (query : (Spec n KemSK).Domain) (before : S × Tracker n) :
    Prod.map id Prod.fst <$> (handler lower query).run before = (untracked lower query).run before.1 := by
  cases query with
  | inl query => simp only [handler, untracked, StateT.run, Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta, id_map']
  | inr active => rfl

/-- The actual arbitrary adaptive source continuation is preserved after erasing private tracking. -/
theorem program_erases (lower : QueryImpl (Original n KemSK) (StateT S (OracleComp base)))
    (work : OracleComp (Spec n KemSK) A) (before : S × Tracker n) :
    Prod.map id Prod.fst <$> (simulateQ (handler lower) work).run before =
      (simulateQ (untracked lower) work).run before.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (query_erases lower) work before

/-- The selected slot comes from the actual masked demand reply of the privately marked callback. -/
theorem capture_hidden (reference : Reference n) (before : Tracker n)
    (active : before.active = true) (empty : before.selected = none) :
    (capture (some (.hidden reference)) before).selected = some reference.slot := by
  simp only [capture, empty, active, ite_true]

/-- A retained selected slot survives every subsequent demand reply. -/
theorem capture_retains (answer : Option (Choice n)) (before : Tracker n) (slot : Slot n)
    (retained : before.selected = some slot) : (capture answer before).selected = some slot := by
  simp only [capture, retained]

private theorem annotate_retains (query : (Original n KemSK).Domain) (answer : (Original n KemSK).Range query)
    (before : Tracker n) (slot : Slot n) (retained : before.selected = some slot) :
    (annotate query answer before).selected = some slot := by
  rcases query with (ordinary | message) | (world | ctx)
  · exact retained
  · exact capture_retains answer before slot retained
  · exact retained
  · exact retained

/-- Even a later marker or terminal native failure cannot overwrite an earlier selected slot. -/
theorem query_retains (lower : QueryImpl (Original n KemSK) (StateT S (OracleComp base)))
    (query : (Spec n KemSK).Domain) (before : S × Tracker n) (slot : Slot n)
    (retained : before.2.selected = some slot)
    (result : (Spec n KemSK).Range query × (S × Tracker n))
    (supported : result ∈ support ((handler lower query).run before)) : result.2.2.selected = some slot := by
  cases query with
  | inl query =>
    simp only [handler, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨reply, _reached, rfl⟩ := supported
    exact annotate_retains query reply.1 before.2 slot retained
  | inr active =>
    simp only [handler, StateT.run, mem_support_pure_iff] at supported
    cases supported
    exact retained

/-- Persistence holds for the whole adaptive continuation, without a success or later-Finish condition. -/
theorem program_retains (lower : QueryImpl (Original n KemSK) (StateT S (OracleComp base)))
    (work : OracleComp (Spec n KemSK) A) (before : S × Tracker n) (slot : Slot n)
    (retained : before.2.selected = some slot) (result : A × (S × Tracker n))
    (supported : result ∈ support ((simulateQ (handler lower) work).run before)) : result.2.2.selected = some slot := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact retained
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨step, reached, continued⟩ := supported
    exact ih step.1 step.2 (query_retains lower query before slot retained step reached) continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.query_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.query_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.program_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.program_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture_hidden' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture_hidden

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture_retains' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture_retains

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.query_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.query_retains

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.program_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.program_retains
