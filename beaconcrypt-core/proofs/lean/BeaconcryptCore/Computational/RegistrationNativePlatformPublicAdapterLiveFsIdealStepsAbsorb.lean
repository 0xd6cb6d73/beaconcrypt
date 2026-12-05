-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsPhase
/-! Original public and read callbacks retain every previously raised stop flag and every admitted-test count. The outer escape bit is sticky independently of reply success. These all-state facts provide absorption; positive stored counts are derived separately on reachable executions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VSpec lowG afterLowG scopeG readG readK)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {source : RegistrationNativeMldsa.Source} {KemSK ObsT T A : Type}

/-- The actual two-query low callback keeps the entering stop flag on every supported outcome. -/
theorem low_flag_frame
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (lastOf : ObsT → Option CellService.Handle)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : StateG CellService.Handle source KemSK × T)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack (lowG lastOf scope) implementation query).run before)) :
    result.2.1.flag = before.1.flag := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run] at reached
  simp only [mem_support_bind_iff] at reached
  obtain ⟨seen, _, answer, _, returned⟩ := reached
  have actual := eq_of_mem_support_pure _ returned
  subst result
  rfl

/-- Arbitrary adaptive low programs retain the same client stop flag through all actual lower effects. -/
theorem low_program_flag_frame
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (lastOf : ObsT → Option CellService.Handle)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : StateG CellService.Handle source KemSK × T) (result : A × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((simulateQ (stack (lowG lastOf scope) implementation) work).run before)) :
    result.2.1.flag = before.1.flag := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query (stack (lowG lastOf scope) implementation)
    (fun current => current.1.flag = before.1.flag) ?_ work before rfl result reached
  intro query current held actual called
  exact (low_flag_frame implementation lastOf scope query current actual called).trans held

/-- Committing the actual returned ledger does not replace the reached client's stop flag. -/
theorem ledger_flag_frame
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (lastOf : ObsT → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : StateG CellService.Handle source KemSK × T)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith draw lastOf crypto serverKid bounds)
      implementation query).run before)) : result.2.1.flag = before.1.flag := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run, support_map, Set.mem_image] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact low_program_flag_frame implementation lastOf (scopeG query before.1) _ before actual called

/-- Every original read continuation either keeps a raised flag or raises it itself. -/
theorem read_source_flag_absorbs (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG CellService.Handle source KemSK) (already : before.flag = true)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × StateG CellService.Handle source KemSK)
    (reached : result ∈ support ((readG (ObsT := ObsT) refused request).run before)) : result.2.flag = true := by
  change result ∈ support ((do
    let reply ← (VSpec CellService.Handle ObsT source KemSK).query (.read before.ledger.ledger.transcript request)
    readK refused request before reply) : OracleComp (VSpec CellService.Handle ObsT source KemSK) _) at reached
  simp only [mem_support_bind_iff] at reached
  obtain ⟨reply, _, reached⟩ := reached
  cases reply with
  | policy | stopped =>
      simp only [readK, mem_support_pure_iff] at reached
      subst result
      rfl
  | value reply =>
      simp only [readK, mem_support_pure_iff] at reached
      subst result
      exact already
  | kem handle =>
      cases handle with
      | none =>
          simp only [readK, pure_bind, mem_support_pure_iff] at reached
          subst result
          exact already
      | some handle =>
          by_cases excluded : refused = some handle
          · simp only [readK, excluded, ↓reduceIte, pure_bind, mem_support_pure_iff] at reached
            subst result
            exact already
          · simp only [readK, excluded, ↓reduceIte, mem_support_bind_iff, mem_support_pure_iff] at reached
            obtain ⟨answer, _, rfl⟩ := reached
            exact already

/-- An interpreted live read retains the same entering native ledger, independently of lower replies. -/
theorem read_client_ledger_frame
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG CellService.Handle source KemSK) (lowerBefore : T)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × StateG CellService.Handle source KemSK) × T)
    (reached : result ∈ support ((simulateQ implementation ((readG refused request).run before)).run lowerBefore)) :
    result.1.2.ledger = before.ledger := by
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.read_source_ledger refused request before result.1
    (supported_state_interpretation implementation _ lowerBefore result reached)

/-- The actual interpreted read callback cannot clear an already raised stop flag. -/
theorem read_client_flag_absorbs
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG CellService.Handle source KemSK) (already : before.flag = true) (lowerBefore : T)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × StateG CellService.Handle source KemSK) × T)
    (reached : result ∈ support ((simulateQ implementation ((readG refused request).run before)).run lowerBefore)) :
    result.1.2.flag = true := by
  exact read_source_flag_absorbs refused request before already result.1
    (supported_state_interpretation implementation _ lowerBefore result reached)

/-- The complete original public/read client never decreases its admitted-test count. -/
theorem client_count_mono
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (lastOf : ObsT → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : StateG CellService.Handle source KemSK × T)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Range query × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith draw lastOf crypto serverKid bounds refused)
      implementation query).run before)) : testCount before.1.ledger.ledger ≤ testCount result.2.1.ledger.ledger := by
  cases query with
  | inl publicQuery => exact ledger_count_mono implementation draw lastOf crypto serverKid bounds publicQuery before result reached
  | inr request =>
      rw [stack_apply, support_map, Set.mem_image] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      rw [read_client_ledger_frame implementation refused request before.1 before.2 actual called]

/-- Every actual public/read callback preserves positive stored sessions. -/
theorem client_positive
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (lastOf : ObsT → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : StateG CellService.Handle source KemSK × T) (held : PositiveTest before.1.ledger.ledger)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Range query × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith draw lastOf crypto serverKid bounds refused)
      implementation query).run before)) : PositiveTest result.2.1.ledger.ledger := by
  cases query with
  | inl publicQuery => exact ledger_positive implementation draw lastOf crypto serverKid bounds publicQuery before held result reached
  | inr request =>
      rw [stack_apply, support_map, Set.mem_image] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      rw [read_client_ledger_frame implementation refused request before.1 before.2 actual called]
      exact held

/-- The complete public/read client cannot clear its sticky stop flag. -/
theorem client_flag_absorbs
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (lastOf : ObsT → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : StateG CellService.Handle source KemSK × T) (already : before.1.flag = true)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Range query × (StateG CellService.Handle source KemSK × T))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith draw lastOf crypto serverKid bounds refused)
      implementation query).run before)) : result.2.1.flag = true := by
  cases query with
  | inl publicQuery => exact (ledger_flag_frame implementation draw lastOf crypto serverKid bounds publicQuery before result reached).trans already
  | inr request =>
      rw [stack_apply, support_map, Set.mem_image] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact read_client_flag_absorbs implementation refused request before.1 already before.2 actual called


section Record
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (CoreState AdversarySpec innerFlat recordFlat wordWith)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady (FlatState)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger (drawConst)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (countedCtx)
variable {n : Nat} {P E J : Type} {base : OracleSpec J} [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World) (stop : Direction → Nat)
variable (direction : Direction) (position : Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)

/-- The actual unchanged record family preserves counts, positive sessions and both sticky flags on every supported query outcome. -/
theorem record_progress (bit : Bool) (query : (AdversarySpec source KemSK).Domain)
    (before : FlatState n source P KemSK)
    (result : (AdversarySpec source KemSK).Range query × FlatState n source P KemSK)
    (reached : result ∈ support ((recordFamily cfg rootIndex target world stop direction position serverKid bounds bit query).run before)) :
    testCount before.1.1.ledger.ledger ≤ testCount result.2.1.1.ledger.ledger ∧
      (PositiveTest before.1.1.ledger.ledger → PositiveTest result.2.1.1.ledger.ledger) ∧
      (before.1.1.flag = true → result.2.1.1.flag = true) ∧
      (before.2 = true → result.2.2 = true) := by
  have actual := RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_result
    (innerFlat cfg rootIndex target world stop direction position (drawConst bit) serverKid bounds)
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before result reached
  let implementation := wordWith cfg rootIndex target world stop direction position
    (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
  let lastOf : List (Option CellService.Handle) → Option CellService.Handle :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
  refine ⟨client_count_mono implementation (drawConst bit) lastOf cfg.setup.source.crypto serverKid bounds
    (some target.2.val) query before.1 (result.1, result.2.1) actual.1, ?_, ?_, ?_⟩
  · intro held
    exact client_positive implementation (drawConst bit) lastOf cfg.setup.source.crypto serverKid bounds
      (some target.2.val) query before.1 held (result.1, result.2.1) actual.1
  · intro already
    exact client_flag_absorbs implementation (drawConst bit) lastOf cfg.setup.source.crypto serverKid bounds
      (some target.2.val) query before.1 already (result.1, result.2.1) actual.1
  · intro already
    rw [actual.2, already, Bool.true_or]

/-- Badness is absorbing on every state, without a reachability or admission hypothesis. -/
theorem absorb (bit : Bool) (query : (AdversarySpec source KemSK).Domain)
    (before : FlatState n source P KemSK) (already : badR (piR direction position before))
    (result : (AdversarySpec source KemSK).Range query × FlatState n source P KemSK)
    (reached : result ∈ support ((recordFamily cfg rootIndex target world stop direction position serverKid bounds bit query).run before)) :
    badR (piR direction position result.2) := by
  have facts := record_progress cfg rootIndex target world stop direction position serverKid bounds bit query before result reached
  have old := (bad_factors direction position before).mp already
  apply (bad_factors direction position result.2).mpr
  rcases old with flagged | escaped | counted
  · exact Or.inl (facts.2.2.1 flagged)
  · exact Or.inr (Or.inl (facts.2.2.2 escaped))
  · exact Or.inr (Or.inr (Nat.le_trans counted facts.1))

/-- Positive test counts remain an internal invariant of the joint false/true reachable closure. -/
theorem reachable_positive (initial : FlatState n source P KemSK)
    (held : PositiveTest initial.1.1.ledger.ledger) (before : FlatState n source P KemSK)
    (reachable : ReachR (recordFamily cfg rootIndex target world stop direction position serverKid bounds) initial before) :
    PositiveTest before.1.1.ledger.ledger := by
  induction reachable with
  | init => exact held
  | step bit query current actual prior called ih =>
      exact (record_progress cfg rootIndex target world stop direction position serverKid bounds bit query current actual called).2.1 ih

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

omit primitive in
/-- The actual initialized record state starts with the original empty ledger. -/
theorem initial_positive {R : Type} (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) :
    PositiveTest (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready).1.1.ledger.ledger :=
  positive_empty

/-- Every jointly reachable actual initialized record state has a positive stored test count. -/
theorem reachable_initial_positive {R : Type} (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (before : FlatState n source P KemSK)
    (reachable : ReachR (recordFamily cfg rootIndex target world stop direction position serverKid bounds)
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready) before) :
    PositiveTest before.1.1.ledger.ledger :=
  reachable_positive cfg rootIndex target world stop direction position serverKid bounds _
    (initial_positive previous ready) before reachable

/-- A nonbad reachable tested state has count exactly one; the unreachable count-zero session needs no caller exclusion. -/
theorem reachable_single {R : Type} (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (before : FlatState n source P KemSK)
    (reachable : ReachR (recordFamily cfg rootIndex target world stop direction position serverKid bounds)
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready) before)
    (safe : ¬ badR (piR direction position before)) :
    before.1.1.ledger.ledger.test = none ∨
      ∃ session, before.1.1.ledger.ledger.test = some session ∧ session.count = 1 := by
  have positive := reachable_initial_positive cfg rootIndex target world stop direction position serverKid bounds previous ready before reachable
  cases present : before.1.1.ledger.ledger.test with
  | none => exact Or.inl rfl
  | some session =>
      have lower := positive session present
      have upper : ¬ 2 ≤ session.count := by
        intro large
        apply safe
        apply (bad_factors direction position before).mpr
        right
        right
        simpa only [present, Option.map_some, Option.getD_some] using large
      exact Or.inr ⟨session, rfl, by omega⟩

end Record

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.low_flag_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.low_flag_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.low_flag_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.low_program_flag_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.low_program_flag_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.low_program_flag_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.low_flag_frame,
  OracleComp.simulateQ_run_preserves_inv_of_query]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_flag_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_flag_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_flag_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.low_program_flag_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_source_flag_absorbs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_source_flag_absorbs

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_source_flag_absorbs includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_client_ledger_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_client_ledger_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_client_ledger_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.read_source_ledger,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_state_interpretation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_client_flag_absorbs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_client_flag_absorbs

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_client_flag_absorbs includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_source_flag_absorbs,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.supported_state_interpretation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_count_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_count_mono

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_count_mono includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_count_mono,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_client_ledger_frame]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_positive

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_positive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_positive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_client_ledger_frame]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_flag_absorbs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_flag_absorbs

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_flag_absorbs includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_flag_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_client_flag_absorbs]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_progress

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_progress includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_count_mono,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_positive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_flag_absorbs,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_result]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.absorb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.absorb

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.absorb includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_progress,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.bad_factors]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reachable_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reachable_positive

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reachable_positive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_progress]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.initial_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.initial_positive

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.initial_positive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.positive_empty]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reachable_initial_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reachable_initial_positive

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reachable_initial_positive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.initial_positive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reachable_positive]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reachable_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reachable_single

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reachable_single includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reachable_initial_positive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.bad_factors]
