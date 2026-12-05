-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRouting

/-! Test snapshots append at the actual low send boundary and retain their original first capture. The original ledger commits its returned ledger on the same reached client, and a still-waiting ledger has made no test capture. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VSpec lowG afterLowG)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply stack_run)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (Snapshot note)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope isSend)
variable {source : RegistrationNativeMldsa.Source} {KemSK T A ObsT : Type}

private theorem bind_apply {S X Y : Type} (work : StateT S ProbComp X)
    (next : X → StateT S ProbComp Y) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl

private theorem pure_apply {S X : Type} (value : X) (before : S) :
    (pure value : StateT S ProbComp X) before = pure (value, before) := rfl

/-- The actual capture rule either retains the original list or appends exactly its new snapshot. -/
theorem note_prefix (scope : Option Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (depth : Option Nat) (roster : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.Roster)
    (roots : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Roots CellService.Handle)
    (past : List (Snapshot CellService.Handle)) :
    ∃ added, note scope query depth roster roots past = past ++ added := by
  cases scope with
  | none => exact ⟨[], (List.append_nil _).symm⟩
  | some selected =>
      by_cases sends : isSend query = true
      · exact ⟨[⟨selected, depth, roots (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner selected.handle), roster⟩], by simp only [note, sends, ite_true]⟩
      · exact ⟨[], by simp only [note, sends, Bool.false_eq_true, ite_false, List.append_nil]⟩

/-- The complete low callback executes its actual view and low operation before the literal client update. -/
theorem low_run
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (lastOf : ObsT → Option CellService.Handle) (scope : Option Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : StateG CellService.Handle source KemSK × T) :
    (stack (lowG lastOf scope) implementation query).run before = (do
      let seen ← (implementation .view).run before.2
      let answer ← (implementation (.low seen.1.parsed query)).run seen.2
      pure (answer.1.1, (afterLowG lastOf scope query answer.1.1 answer.1.2 seen.1 before.1, answer.2))) := by
  rw [stack_apply]
  simp only [lowG, StateT.run, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    bind_apply, pure_apply, map_bind, map_pure]


/-- Every actual low callback retains the complete old snapshot list as its prefix, independently of replies and native effects. -/
theorem low_prefix
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (lastOf : ObsT → Option CellService.Handle) (scope : Option Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : StateG CellService.Handle source KemSK × T)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack (lowG lastOf scope) implementation query).run before)) :
    ∃ added, result.2.1.snapshots = before.1.snapshots ++ added := by
  rw [low_run] at reached
  simp only [mem_support_bind_iff] at reached
  obtain ⟨seen, _, answer, _, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact note_prefix scope query (scope.bind seen.1.depth) seen.1.roster before.1.roots before.1.snapshots

/-- An ordinary or fresh scope cannot create a test snapshot, on any original low callback outcome. -/
theorem low_none
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (lastOf : ObsT → Option CellService.Handle)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : StateG CellService.Handle source KemSK × T)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack (lowG lastOf none) implementation query).run before)) :
    result.2.1.snapshots = before.1.snapshots := by
  rw [low_run] at reached
  simp only [mem_support_bind_iff] at reached
  obtain ⟨seen, _, answer, _, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  rfl

/-- Arbitrary adaptive low programs can only append test captures to their original snapshot list. -/
theorem low_program_prefix
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (lastOf : ObsT → Option CellService.Handle) (scope : Option Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : StateG CellService.Handle source KemSK × T)
    (result : A × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((simulateQ (stack (lowG lastOf scope) implementation) work).run before)) :
    ∃ added, result.2.1.snapshots = before.1.snapshots ++ added := by
  apply OracleComp.simulateQ_run_preservesInv _
    (fun current : StateG CellService.Handle source KemSK × T =>
      ∃ added, current.1.snapshots = before.1.snapshots ++ added) ?_ work before ⟨[], (List.append_nil _).symm⟩ result reached
  intro query current held actual called
  obtain ⟨early, prior⟩ := held
  obtain ⟨later, after⟩ := low_prefix implementation lastOf scope query current actual called
  exact ⟨early ++ later, by rw [after, prior, List.append_assoc]⟩

/-- A complete low program in an ordinary or fresh scope leaves test captures literally unchanged. -/
theorem low_program_none
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (lastOf : ObsT → Option CellService.Handle)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : StateG CellService.Handle source KemSK × T)
    (result : A × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((simulateQ (stack (lowG lastOf none) implementation) work).run before)) :
    result.2.1.snapshots = before.1.snapshots := by
  apply OracleComp.simulateQ_run_preservesInv _
    (fun current : StateG CellService.Handle source KemSK × T => current.1.snapshots = before.1.snapshots)
    ?_ work before rfl result reached
  intro query current held actual called
  exact (low_none implementation lastOf query current actual called).trans held

/-- The actual outer ledger commits its returned ledger on the same client, retaining every earlier test capture. -/
theorem ledger_prefix
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (lastOf : ObsT → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : StateG CellService.Handle source KemSK × T)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith draw lastOf crypto serverKid bounds)
      implementation query).run before)) :
    ∃ added, result.2.1.snapshots = before.1.snapshots ++ added := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact low_program_prefix implementation lastOf _ _ before actual called

/-- A missing test scope remains missing through the whole original ledger/lower program and its actual commit. -/
theorem ledger_none
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (lastOf : ObsT → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : StateG CellService.Handle source KemSK × T)
    (scope : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG query before.1 = none)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith draw lastOf crypto serverKid bounds)
      implementation query).run before)) : result.2.1.snapshots = before.1.snapshots := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  rw [scope] at called
  exact low_program_none implementation lastOf _ before actual called


/-- Appending later captures cannot change an already recorded first snapshot. -/
theorem head_prefix (past later : List (Snapshot CellService.Handle)) (first : Snapshot CellService.Handle)
    (present : past.head? = some first) (appended : ∃ added, later = past ++ added) : later.head? = some first := by
  obtain ⟨added, rfl⟩ := appended
  cases past with
  | nil => cases present
  | cons head tail => exact present

private theorem interpreted_support {J X : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT T ProbComp)) (work : OracleComp spec X)
    (before : T) (result : X × T)
    (reached : result ∈ support ((simulateQ implementation work).run before)) : result.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset implementation work before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, reached, rfl⟩

private theorem read_k_frame (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG CellService.Handle source KemSK)
    (decision : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × StateG CellService.Handle source KemSK)
    (reached : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK
      (ObsT := ObsT) refused request before decision)) :
    result.2.snapshots = before.snapshots ∧ result.2.ledger = before.ledger := by
  cases decision with
  | policy =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨rfl, rfl⟩
  | stopped =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨rfl, rfl⟩
  | value reply =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact ⟨rfl, rfl⟩
  | kem handle =>
      cases handle with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, pure_bind,
            support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact ⟨rfl, rfl⟩
      | some handle =>
          by_cases blocked : refused = some handle
          · simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, blocked, ite_true, pure_bind,
              support_pure, Set.mem_singleton_iff] at reached
            subst result
            exact ⟨rfl, rfl⟩
          · simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, blocked, ite_false,
              mem_support_bind_iff] at reached
            obtain ⟨secret, _, returned⟩ := reached
            simp only [support_pure, Set.mem_singleton_iff] at returned
            subst result
            exact ⟨rfl, rfl⟩

/-- Every original disclosure outcome leaves both its test ledger and captured snapshots unchanged. -/
theorem read_frame
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG CellService.Handle source KemSK × T)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG refused)
      implementation request).run before)) :
    result.2.1.snapshots = before.1.snapshots ∧ result.2.1.ledger = before.1.ledger := by
  rw [stack_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have raw := interpreted_support implementation _ before.2 actual called
  change actual.1 ∈ support ((liftM ((VSpec CellService.Handle ObsT source KemSK).query
    (.read before.1.ledger.ledger.transcript request)) : OracleComp
      (VSpec CellService.Handle ObsT source KemSK)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK)) >>=
        RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK refused request before.1) at raw
  obtain ⟨decision, _, continued⟩ := OracleComp.mem_support_bind_peel _ _ raw
  exact read_k_frame refused request before.1 decision actual.1 continued


local notation "codecP" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-- No nontriggering original public callback can capture a test send, including every inadmissible test. -/
theorem ledger_quiet
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (lastOf : ObsT → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (quiet : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.publicAdmitted query = false)
    (before : StateG CellService.Handle source KemSK × T)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith draw lastOf crypto serverKid bounds)
      implementation query).run before)) : result.2.1.snapshots = before.1.snapshots := by
  cases query with
  | inl core => exact ledger_none implementation draw lastOf crypto serverKid bounds (.inl core) before rfl result reached
  | inr secrecy =>
      cases secrecy with
      | fresh handle length =>
          exact ledger_none implementation draw lastOf crypto serverKid bounds (.inr (.fresh handle length)) before rfl result reached
      | test handle left right =>
          have disallowed : ¬ PqxdhDeploymentSecrecy.Admissible
              (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) := by
            simpa only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.publicAdmitted,
              RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy,
              RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.admitted, decide_eq_false_iff_not] using quiet
          have skipped : ∃ ledger, ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith
              draw crypto codecP serverKid bounds .P (.inr (.test handle left right))).run before.1.ledger) = pure (none, ledger) := by
            rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.secrecy_run]
            simp only [RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy,
              RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith, StateT.run,
              disallowed, ite_false, simulateQ_pure, map_pure]
            exact ⟨_, rfl⟩
          obtain ⟨ledger, skipped⟩ := skipped
          rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run, skipped] at reached
          change result ∈ support (pure (none, ({before.1 with ledger := ledger}, before.2)) : ProbComp _) at reached
          simp only [support_pure] at reached
          subst result
          rfl


variable (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
variable (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (lastOf : ObsT → Option CellService.Handle)
variable (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)

/-- The complete original public/read client can only append to the actual captured test list. -/
theorem client_prefix
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : StateG CellService.Handle source KemSK × T)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Range query × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith draw lastOf crypto serverKid bounds refused)
      implementation query).run before)) : ∃ added, result.2.1.snapshots = before.1.snapshots ++ added := by
  cases query with
  | inl query => exact ledger_prefix implementation draw lastOf crypto serverKid bounds query before result reached
  | inr request =>
      have same := (read_frame implementation refused request before result reached).1
      exact ⟨[], by rw [same, List.append_nil]⟩

/-- Every nontriggering original query leaves the actual test head and list unchanged. -/
theorem client_quiet
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (quiet : (match query with | .inl publicQuery => RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.publicAdmitted publicQuery | .inr _ => false) = false)
    (before : StateG CellService.Handle source KemSK × T)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Range query × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith draw lastOf crypto serverKid bounds refused)
      implementation query).run before)) : result.2.1.snapshots = before.1.snapshots := by
  cases query with
  | inl query => exact ledger_quiet implementation draw lastOf crypto serverKid bounds query quiet before result reached
  | inr request => exact (read_frame implementation refused request before result reached).1

/-- A client whose original first-test ledger is still waiting has made no test capture. -/
def Waiting (client : StateG CellService.Handle source KemSK) : Prop :=
  client.ledger.ledger.test.isNone = true → client.snapshots = []

/-- The actual empty initial client supplies the waiting/capture association internally. -/
theorem waiting_initial : Waiting
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH (source := source) (KemSK := KemSK)) := fun _ => rfl

/-- The accepted phase law and actual no-capture branches preserve the waiting association on the same reached client. -/
theorem client_waiting
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : StateG CellService.Handle source KemSK × T) (held : Waiting before.1)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Range query × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith draw lastOf crypto serverKid bounds refused)
      implementation query).run before)) : Waiting result.2.1 := by
  cases query with
  | inl query =>
      intro later
      have phase := RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_phase draw lastOf crypto serverKid
        bounds implementation query before result reached
      have both := Bool.and_eq_true_iff.mp (phase.symm.trans later)
      have quiet : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.publicAdmitted query = false := by
        simpa only [Bool.not_eq_true'] using both.2
      exact (ledger_quiet implementation draw lastOf crypto serverKid bounds query quiet before result reached).trans (held both.1)
  | inr request =>
      intro later
      have fields := read_frame implementation refused request before result reached
      rw [fields.2] at later
      exact fields.1.trans (held later)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.note_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.note_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.note_prefix includes [
  List.append_nil]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.note_prefix]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_none

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_none includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_program_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_prefix]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_program_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_program_none

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_program_none includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_none]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.ledger_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.ledger_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.ledger_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_program_prefix]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.ledger_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.ledger_none

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.ledger_none includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_program_none]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.head_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.head_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.read_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.read_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.read_frame includes [
  OracleComp.support_simulateQ_run'_subset]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.ledger_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.ledger_quiet

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.ledger_quiet includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.secrecy_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.client_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.client_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.client_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.ledger_prefix]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.client_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.client_quiet

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.client_quiet includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.ledger_quiet]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.Waiting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.Waiting

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.waiting_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.waiting_initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.client_waiting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.client_waiting

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.client_waiting includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_phase]
