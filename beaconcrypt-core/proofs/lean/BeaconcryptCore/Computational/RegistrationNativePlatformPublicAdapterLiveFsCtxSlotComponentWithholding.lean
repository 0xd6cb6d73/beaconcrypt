-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentMarkedClient

/-! Both actual marked event probabilities vanish internally under SlotClient. Existing protected-query exactness then compares complete adaptive source/slot event probabilities at their SAME full represented state; no client zero/source/read-safety promise is assumed. The selected-key conjunct is retained with an arbitrary additional private event gate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {source : RegistrationNativeMldsa.Source} {KemSK Root ObsT U A S J : Type} {Upper : OracleSpec J}

/-- The original selected-key retaining event, with any additional private gate; the full represented backend state is still available to that private gate. -/
noncomputable def event (key : CtxRomAuth.CtxKey) (ok : A × U → Bool) (cands : A × U → List CtxRomAuth.CtxKey)
    (extra : (A × U) × S → Bool) (result : (A × U) × S) : Bool :=
  extra result && (ok result.1 && !decide (key ∈ cands result.1))

/-- Proof-only full-state representation of the literal arbitrary upper program; this is not an added runtime query service. -/
def represented (upper : QueryImpl Upper (StateT U (OracleComp (VSpec Root ObsT source KemSK))))
    (work : OracleComp Upper A) (upperBefore : U) (before : S) :
    OracleComp (ExplicitState.Spec (VSpec Root ObsT source KemSK) S) ((A × U) × S) :=
  (simulateQ ExplicitState.queries ((simulateQ upper work).run upperBefore)).run before

/-- The existing protected-query tracker retains exactly the SAME complete upper/backend/marker execution. -/
theorem tracked_run
    (impl : QueryImpl (VSpec Root ObsT source KemSK) (StateT S ProbComp)) (prot : VQuery → S → Bool)
    (upper : QueryImpl Upper (StateT U (OracleComp (VSpec Root ObsT source KemSK))))
    (work : OracleComp Upper A) (upperBefore : U) (before : S) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.track
      (fun query => prot query.1 query.2) (ExplicitState.implementation impl))
      (represented upper work upperBefore before)).run false =
      (fun result : A × (U × (S × Bool)) => (((result.1, result.2.1), result.2.2.1), result.2.2.2)) <$>
        (simulateQ (MarkedClient.implementation impl prot upper) work).run (upperBefore, (before, false)) := by
  rw [represented, ExplicitState.track_run, MarkedClient.program_run, Functor.map_map]

variable {n : Nat} {P E K : Type} {base : OracleSpec K} {budget : PqxdhDeploymentInterface.Budget}
variable [primitive : AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
variable (upper : QueryImpl Upper (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (core : U → StateG CellService.Handle source KemSK) (refused : Option Nat)
variable (ok : A × U → Bool) (cands : A × U → List CtxRomAuth.CtxKey)
variable (discipline : SlotClient upper core refused ok cands)
variable (extra : (A × U) × (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) → Bool)

include discipline in
/-- The actual source marked event has probability zero, derived internally from its adaptive core invariant and unchanged selected-key conjunct. -/
theorem source_zero (work : OracleComp Upper A) (upperBefore : U)
    (before : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) :
    Pr{let result ← (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.track
      (fun query => MarkedClient.marker target query.1 query.2)
      (ExplicitState.implementation (sourceWord cfg rootIndex target world stop direction ordinal)))
      (represented upper work upperBefore before)).run false}[event (CellService.keyAt cfg.setup.source world (direction, ordinal)) ok cands extra result.1 = true ∧ result.2 = true] = 0 := by
  rw [tracked_run, prEvent_map]
  apply prEvent_eq_zero_of_forall_mem_support
  intro result supported success
  have impossible := MarkedClient.source_event_false cfg rootIndex target world stop direction ordinal
    upper core refused ok cands discipline work upperBefore before result supported success.2
  simp only [event, impossible, Bool.and_false] at success
  cases success.1

include discipline in
/-- The actual slot marked event has probability zero, derived internally from its adaptive core invariant and unchanged selected-key conjunct. -/
theorem slot_zero (work : OracleComp Upper A) (upperBefore : U)
    (before : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) :
    Pr{let result ← (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.track
      (fun query => MarkedClient.marker target query.1 query.2)
      (ExplicitState.implementation (interpretedWord cfg rootIndex target world stop direction ordinal)))
      (represented upper work upperBefore before)).run false}[event (CellService.keyAt cfg.setup.source world (direction, ordinal)) ok cands extra result.1 = true ∧ result.2 = true] = 0 := by
  rw [tracked_run, prEvent_map]
  apply prEvent_eq_zero_of_forall_mem_support
  intro result supported success
  have impossible := MarkedClient.slot_event_false cfg rootIndex target world stop direction ordinal
    upper core refused ok cands discipline work upperBefore before result supported success.2
  simp only [event, impossible, Bool.and_false] at success
  cases success.1

section Backend
attribute [local irreducible] sourceWord interpretedWord represented event

include discipline in
/-- Exact adaptive event equality between the source-only restored comparator and the actual unfiltered component Word. Both zeroes and all unmarked callback equalities are derived internally. This is event probability equality, not an unmasked after-bad full-state equality. -/
theorem withhold_backend (work : OracleComp Upper A) (upperBefore : U)
    (before : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) :
    Pr{let result ← (simulateQ (sourceWord cfg rootIndex target world stop direction ordinal)
      ((simulateQ upper work).run upperBefore)).run before}[event (CellService.keyAt cfg.setup.source world (direction, ordinal)) ok cands extra result = true] =
    Pr{let result ← (simulateQ (interpretedWord cfg rootIndex target world stop direction ordinal)
      ((simulateQ upper work).run upperBefore)).run before}[event (CellService.keyAt cfg.setup.source world (direction, ordinal)) ok cands extra result = true] := by
  have agree : ∀ query : (ExplicitState.Spec
      (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK)
      (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))).Domain,
      MarkedClient.marker target query.1 query.2 = false →
      ExplicitState.implementation (sourceWord cfg rootIndex target world stop direction ordinal) query =
        ExplicitState.implementation (interpretedWord cfg rootIndex target world stop direction ordinal) query := by
    intro query clear
    change queryWithheld target query.1 query.2.1 = false at clear
    exact source_word_agreement cfg rootIndex target world stop direction ordinal query.1 query.2.1 query.2.2 clear
  have stopped := RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stop_exact
    (fun query => MarkedClient.marker target query.1 query.2)
    (ExplicitState.implementation (sourceWord cfg rootIndex target world stop direction ordinal))
    (ExplicitState.implementation (interpretedWord cfg rootIndex target world stop direction ordinal)) agree
    (represented upper work upperBefore before)
    (event (CellService.keyAt cfg.setup.source world (direction, ordinal)) ok cands extra)
    (source_zero cfg rootIndex target world stop direction ordinal upper core refused ok cands discipline extra work upperBefore before)
    (slot_zero cfg rootIndex target world stop direction ordinal upper core refused ok cands discipline extra work upperBefore before)
  simpa only [represented, ExplicitState.program_run] using stopped

end Backend

section Native
attribute [local irreducible] sourceWord interpretedWord represented

include discipline in
/-- The same exact event comparison starts from the original native Word run, using its complete result/Word projection from the SAME source execution. Only the incoming LOCAL prefix and original conversion/length contracts are used here; initialization discharges that prefix later. -/
theorem withhold_native
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion cfg.view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength cfg.setup.source.crypto)
    (work : OracleComp Upper A) (upperBefore : U) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before)
    (nativeExtra : (A × U) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK → Bool) :
    Pr{let result ← (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH cfg rootIndex target)
        ((simulateQ upper work).run upperBefore)).run
        (projectState (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx.2.cache before)))}[(nativeExtra result && (ok result.1 && !decide
        (CellService.keyAt cfg.setup.source world (direction, ordinal) ∈ cands result.1))) = true] =
    Pr{let result ← (simulateQ (interpretedWord cfg rootIndex target world stop direction ordinal)
      ((simulateQ upper work).run upperBefore)).run (before, ctx)}[(nativeExtra (result.1, projectState (CellService.keyAt cfg.setup.source world (direction, ordinal))
        result.2.2.2.cache result.2.1) && (ok result.1 && !decide
        (CellService.keyAt cfg.setup.source world (direction, ordinal) ∈ cands result.1))) = true] := by
  let key := CellService.keyAt cfg.setup.source world (direction, ordinal)
  let extraSource : (A × U) × (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) → Bool :=
    fun result => nativeExtra (result.1, projectState key result.2.2.2.cache result.2.1)
  have sourceLaw := source_program_projection cfg rootIndex target world stop direction ordinal
    converted length ((simulateQ upper work).run upperBefore) before ctx held
  rw [← sourceLaw, prEvent_map]
  exact withhold_backend cfg rootIndex target world stop direction ordinal upper core refused ok cands discipline
    extraSource work upperBefore (before, ctx)

end Native
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.event' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.represented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.represented

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.tracked_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.tracked_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.source_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.source_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.slot_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.slot_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.withhold_backend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.withhold_backend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.withhold_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.withhold_native

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.event includes [
  Bool.and]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.represented includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.tracked_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.track_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.program_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.source_zero includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.source_event_false,
  prEvent_eq_zero_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.slot_zero includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.slot_event_false,
  prEvent_eq_zero_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.withhold_backend includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stop_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.source_zero,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.slot_zero,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_word_agreement]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.withhold_native includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Withholding.withhold_backend,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_program_projection]
