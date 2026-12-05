-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentSlotClient

/-! The four-law client discipline preserves the recorded-key/flag invariant through actual adaptive upper work and every changing backend state. The actual source and slot read evidence is supplied internally at their concrete Word backends; no final caller read-safety, source or zero-probability premise is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request)
variable {source : RegistrationNativeMldsa.Source} {KemSK Root ObsT U A S I J : Type}
variable {Spec : OracleSpec I} {Upper : OracleSpec J}

/-- The literal upper-query run over the actual marked backend, with complete upper/backend state retained by an explicit reassociation. -/
def implementation (impl : QueryImpl (VSpec Root ObsT source KemSK) (StateT S (OracleComp Spec)))
    (prot : VQuery → S → Bool)
    (upper : QueryImpl Upper (StateT U (OracleComp (VSpec Root ObsT source KemSK)))) :
    QueryImpl Upper (StateT (U × (S × Bool)) (OracleComp Spec)) :=
  fun query before => (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (ExplicitState.marked prot impl) ((upper query).run before.1)).run before.2

/-- The same actual full upper/backend/marker run is preserved for every adaptive program; no state is discarded by this structural equation. -/
theorem program_run (impl : QueryImpl (VSpec Root ObsT source KemSK) (StateT S (OracleComp Spec)))
    (prot : VQuery → S → Bool)
    (upper : QueryImpl Upper (StateT U (OracleComp (VSpec Root ObsT source KemSK))))
    (work : OracleComp Upper A) (upperBefore : U) (before : S × Bool) :
    (simulateQ (ExplicitState.marked prot impl) ((simulateQ upper work).run upperBefore)).run before =
      (fun result : A × (U × (S × Bool)) => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (implementation impl prot upper) work).run (upperBefore, before) := by
  apply simulateQ_StateT_StateT_compose upper (ExplicitState.marked prot impl) (implementation impl prot upper)
  intro query state lower
  simp only [implementation, StateT.run, Functor.map_map]
  exact (id_map' _).symm

/-- Every actual adaptive upper program retains earlier evidence and every newly marked read. The incoming invariant is local; initialization at marker false needs none. -/
theorem program_inv
    (impl : QueryImpl (VSpec Root ObsT source KemSK) (StateT S (OracleComp Spec)))
    (prot : VQuery → S → Bool) (blocked : RatchetChain → Prop)
    (only_read : ∀ query before, prot query before = true → ∃ transcript request, query = .read transcript request)
    (read_safe : ∀ transcript request before result,
      result ∈ support ((impl (.read transcript request)).run before) → prot (.read transcript request) before = true →
      ReadHistory.MaterialReadSafe blocked false true result.1)
    (upper : QueryImpl Upper (StateT U (OracleComp (VSpec Root ObsT source KemSK))))
    (core : U → StateG Root source KemSK) (refused : Option Nat)
    (ok : A × U → Bool) (cands : A × U → List CtxRomAuth.CtxKey)
    (discipline : SlotClient upper core refused ok cands)
    (work : OracleComp Upper A) (upperBefore : U) (before : S) (oldMark : Bool)
    (prior : ClientInv blocked (core upperBefore) oldMark)
    (result : A × (U × (S × Bool)))
    (supported : result ∈ support ((simulateQ (implementation impl prot upper) work).run (upperBefore, (before, oldMark)))) :
    ClientInv blocked (core result.2.1) result.2.2.2 := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query (implementation impl prot upper)
    (fun state => ClientInv blocked (core state.1) state.2.2) _ work (upperBefore, (before, oldMark)) prior result supported
  intro query state held actual returned
  change actual ∈ support ((fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (ExplicitState.marked prot impl) ((upper query).run state.1)).run state.2) at returned
  obtain ⟨reached, actualRun, same⟩ := mem_support_map_peel _ _ returned
  subst actual
  exact SlotClient.query_inv impl prot blocked only_read read_safe upper core refused ok cands discipline
    query state.1 state.2.1 state.2.2 held reached actualRun

/-- The initialized marker is false, so the adaptive invariant requires no initial core flag/history or caller invariant certificate. -/
theorem initial_inv
    (impl : QueryImpl (VSpec Root ObsT source KemSK) (StateT S (OracleComp Spec)))
    (prot : VQuery → S → Bool) (blocked : RatchetChain → Prop)
    (only_read : ∀ query before, prot query before = true → ∃ transcript request, query = .read transcript request)
    (read_safe : ∀ transcript request before result,
      result ∈ support ((impl (.read transcript request)).run before) → prot (.read transcript request) before = true →
      ReadHistory.MaterialReadSafe blocked false true result.1)
    (upper : QueryImpl Upper (StateT U (OracleComp (VSpec Root ObsT source KemSK))))
    (core : U → StateG Root source KemSK) (refused : Option Nat)
    (ok : A × U → Bool) (cands : A × U → List CtxRomAuth.CtxKey)
    (discipline : SlotClient upper core refused ok cands)
    (work : OracleComp Upper A) (upperBefore : U) (before : S)
    (result : A × (U × (S × Bool)))
    (supported : result ∈ support ((simulateQ (implementation impl prot upper) work).run (upperBefore, (before, false)))) :
    ClientInv blocked (core result.2.1) result.2.2.2 := by
  apply program_inv impl prot blocked only_read read_safe upper core refused ok cands discipline
    work upperBefore before false _ result supported
  intro impossible
  cases impossible

open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {P E K : Type} {base : OracleSpec K} {budget : PqxdhDeploymentInterface.Budget}
variable [primitive : AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- The proof marker is the existing actual hidden-read branch at its reached Word; current CTX cache/counter state remains part of the backend state. -/
noncomputable def marker (query : VQuery)
    (before : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) : Bool :=
  queryWithheld target query before.1

omit primitive in
/-- Only actual read queries can raise this local marker; all transcripts and requests are retained exactly. -/
theorem marker_read (query : VQuery)
    (before : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (marked : marker target query before = true) :
    ∃ transcript request, query = .read transcript request := by
  cases query with
  | read transcript request => exact ⟨transcript, request, rfl⟩
  | view => cases marked
  | low parsed query => cases marked
  | kem handle => cases marked

/-- Actual source read evidence is derived from the SAME supported full reply/state, without a caller read-safety condition. -/
theorem source_read_safe (transcript : List PqxdhDeploymentInterface.Entry) (request : Request)
    (before : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (result : ReadReply source KemSK × (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((sourceWord cfg rootIndex target world stop direction ordinal (.read transcript request)).run before))
    (marked : marker target (.read transcript request) before = true) :
    ReadHistory.MaterialReadSafe
      (fun value => value = ReadHistory.keyValue (CellService.keyAt cfg.setup.source world (direction, ordinal))) false true result.1 := by
  have actual := ReadHistory.source_read_safe cfg rootIndex target world stop direction ordinal transcript request before.1 before.2 false result supported
  change queryWithheld target (.read transcript request) before.1 = true at marked
  simpa only [Bool.false_or, marked] using actual

/-- Actual slot read evidence is derived from the SAME supported full reply/state, retaining its exact stopped constructor. -/
theorem slot_read_safe (transcript : List PqxdhDeploymentInterface.Entry) (request : Request)
    (before : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (result : ReadReply source KemSK × (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((interpretedWord cfg rootIndex target world stop direction ordinal (.read transcript request)).run before))
    (marked : marker target (.read transcript request) before = true) :
    ReadHistory.MaterialReadSafe
      (fun value => value = ReadHistory.keyValue (CellService.keyAt cfg.setup.source world (direction, ordinal))) false true result.1 := by
  have actual := ReadHistory.slot_read_safe cfg rootIndex target world stop direction ordinal transcript request before.1 before.2 false result supported
  change queryWithheld target (.read transcript request) before.1 = true at marked
  simpa only [Bool.false_or, marked] using actual

variable (upper : QueryImpl Upper (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (core : U → StateG CellService.Handle source KemSK) (refused : Option Nat)
variable (ok : A × U → Bool) (cands : A × U → List CtxRomAuth.CtxKey)
variable (discipline : SlotClient upper core refused ok cands)

include discipline in
/-- The actual source backend supplies all local read facts internally for the complete adaptive upper run. Marker initialization removes any caller initial invariant. -/
theorem source_inv (work : OracleComp Upper A) (upperBefore : U) (before : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (result : A × (U × ((State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) × Bool)))
    (supported : result ∈ support ((simulateQ (implementation
      (sourceWord cfg rootIndex target world stop direction ordinal) (marker target) upper) work).run (upperBefore, (before, false)))) :
    ClientInv (fun value => value = ReadHistory.keyValue (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      (core result.2.1) result.2.2.2 := by
  exact initial_inv (sourceWord cfg rootIndex target world stop direction ordinal) (marker target)
    (fun value => value = ReadHistory.keyValue (CellService.keyAt cfg.setup.source world (direction, ordinal)))
    (marker_read target) (source_read_safe cfg rootIndex target world stop direction ordinal)
    upper core refused ok cands discipline work upperBefore before result supported

include discipline in
/-- Any marked actual source execution makes the SAME selected-key retaining gate false. No zero-probability or desired-event condition is assumed. -/
theorem source_event_false (work : OracleComp Upper A) (upperBefore : U) (before : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (result : A × (U × ((State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) × Bool)))
    (supported : result ∈ support ((simulateQ (implementation
      (sourceWord cfg rootIndex target world stop direction ordinal) (marker target) upper) work).run (upperBefore, (before, false))))
    (marked : result.2.2.2 = true) :
    (ok (result.1, result.2.1) && !decide (CellService.keyAt cfg.setup.source world (direction, ordinal) ∈
      cands (result.1, result.2.1))) = false := by
  have held := source_inv cfg rootIndex target world stop direction ordinal upper core refused ok cands discipline
    work upperBefore before result supported
  rw [marked] at held
  exact SlotClient.marked_event_false upper core refused ok cands discipline
    (CellService.keyAt cfg.setup.source world (direction, ordinal)) (result.1, result.2.1) held

include discipline in
/-- The actual slot backend supplies all local read facts internally for the complete adaptive upper run. Marker initialization removes any caller initial invariant. -/
theorem slot_inv (work : OracleComp Upper A) (upperBefore : U) (before : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (result : A × (U × ((State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) × Bool)))
    (supported : result ∈ support ((simulateQ (implementation
      (interpretedWord cfg rootIndex target world stop direction ordinal) (marker target) upper) work).run (upperBefore, (before, false)))) :
    ClientInv (fun value => value = ReadHistory.keyValue (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      (core result.2.1) result.2.2.2 := by
  exact initial_inv (interpretedWord cfg rootIndex target world stop direction ordinal) (marker target)
    (fun value => value = ReadHistory.keyValue (CellService.keyAt cfg.setup.source world (direction, ordinal)))
    (marker_read target) (slot_read_safe cfg rootIndex target world stop direction ordinal)
    upper core refused ok cands discipline work upperBefore before result supported

include discipline in
/-- Any marked actual slot execution makes the SAME selected-key retaining gate false. No zero-probability or desired-event condition is assumed. -/
theorem slot_event_false (work : OracleComp Upper A) (upperBefore : U) (before : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (result : A × (U × ((State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) × Bool)))
    (supported : result ∈ support ((simulateQ (implementation
      (interpretedWord cfg rootIndex target world stop direction ordinal) (marker target) upper) work).run (upperBefore, (before, false))))
    (marked : result.2.2.2 = true) :
    (ok (result.1, result.2.1) && !decide (CellService.keyAt cfg.setup.source world (direction, ordinal) ∈
      cands (result.1, result.2.1))) = false := by
  have held := slot_inv cfg rootIndex target world stop direction ordinal upper core refused ok cands discipline
    work upperBefore before result supported
  rw [marked] at held
  exact SlotClient.marked_event_false upper core refused ok cands discipline
    (CellService.keyAt cfg.setup.source world (direction, ordinal)) (result.1, result.2.1) held

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.implementation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.implementation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.program_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.program_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.program_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.initial_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.initial_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.marker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.marker

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.marker_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.marker_read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.source_read_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.source_read_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.slot_read_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.slot_read_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.source_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.source_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.source_event_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.source_event_false

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.slot_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.slot_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.slot_event_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.slot_event_false

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.implementation includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ExplicitState.marked]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.program_run includes [
  simulateQ_StateT_StateT_compose]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.program_inv includes [
  OracleComp.simulateQ_run_preserves_inv_of_query,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.query_inv]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.initial_inv includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.program_inv]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.marker includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.queryWithheld]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.source_read_safe includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.source_read_safe]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.slot_read_safe includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.slot_read_safe]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.source_inv includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.initial_inv,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.marker_read,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.source_read_safe]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.source_event_false includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.source_inv,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.marked_event_false]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.slot_inv includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.initial_inv,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.marker_read,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.slot_read_safe]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.slot_event_false includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.MarkedClient.slot_inv,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.marked_event_false]
