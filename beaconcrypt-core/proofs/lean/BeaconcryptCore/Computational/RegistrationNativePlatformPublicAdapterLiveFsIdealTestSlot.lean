-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture

/-! The original record ideal has no escape when its final eligible head selects the chosen cell. One adaptive Word invariant retains root/kernel coherence, waiting and the first captured head through the actual fixed-bit test and direct initialized startup. Original zero-seal refusals and all callback outcomes remain. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (CoreState first trigger produced recordFlat innerFlat wordWith)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady (FlatState)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore (HeadAt SnapshotAt)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords (Coherent)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot (Waiting)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A Rng : Type} {base : OracleSpec I}

/-- The actual Word and waiting client stay coherent; an escaped run retains a nonselected first capture forever. -/
def Inv (direction : Direction) (position : Nat) (before : FlatState n source P KemSK) : Prop :=
  Coherent before.1.1 before.1.2.1.1.1 ∧ Waiting before.1.1 ∧
    (before.2 = true → before.1.1.snapshots ≠ [] ∧ ¬ HeadAt direction position before.1.1.snapshots)

private theorem head_safe_prefix (direction : Direction) (position : Nat)
    (past later : List (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot CellService.Handle))
    (nonempty : past ≠ []) (blocked : ¬ HeadAt direction position past)
    (appended : ∃ added, later = past ++ added) : later ≠ [] ∧ ¬ HeadAt direction position later := by
  obtain ⟨added, rfl⟩ := appended
  cases past with
  | nil => exact False.elim (nonempty rfl)
  | cons head tail =>
      constructor
      · intro impossible
        cases impossible
      · intro located
        obtain ⟨snapshot, present, fields⟩ := located
        exact blocked ⟨snapshot, present, fields⟩

/-- Every actual Ready starts the invariant from its same native Word, empty client and false escape flag. -/
theorem initial [PublicWrapperPlatform.Material] [PublicWrapperPlatform.Platform] [AdapterInitEdPrimitive.Operations]
    (direction : Direction) (position : Nat) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source) :
    Inv direction position (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready) := by
  refine ⟨RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_initial _,
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.waiting_initial, ?_⟩
  intro impossible
  cases impossible

/-- A selected actual first head rules out the sticky escape bit in every state satisfying the invariant. -/
theorem selected_safe (direction : Direction) (position : Nat) (before : FlatState n source P KemSK)
    (held : Inv direction position before) (located : HeadAt direction position before.1.1.snapshots) : before.2 = false := by
  apply Bool.of_not_eq_true
  intro escaped
  exact (held.2.2 escaped).2 located


variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (position : Nat)

private theorem escaped_head (bit : Bool) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Domain)
    (before : CoreState n source P KemSK (RandomState × Counts))
    (coherent : Coherent before.1 before.2.1.1.1) (waiting : Waiting before.1)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Range query ×
      CoreState n source P KemSK (RandomState × Counts))
    (reached : result ∈ support ((innerFlat cfg rootIndex target world stop direction position
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit) serverKid bounds query).run before))
    (marked : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before result.2 = true) :
    result.2.1.snapshots ≠ [] ∧ ¬ HeadAt direction position result.2.1.snapshots := by
  have details := marked
  unfold RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep at details
  have active := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp details).1
  cases query with
  | inr request =>
      have fired := active.2
      simp only [trigger] at fired
      cases fired
  | inl publicQuery =>
      cases publicQuery with
      | inl core =>
          have fired := active.2
          simp only [trigger] at fired
          cases fired
      | inr secrecy =>
          cases secrecy with
          | fresh handle length =>
              have fired := active.2
              simp only [trigger] at fired
              cases fired
          | test handle left right =>
              have noTest : before.1.ledger.ledger.test = none := by
                cases seen : before.1.ledger.ledger.test with
                | none => rfl
                | some session =>
                    have isNone : before.1.ledger.ledger.test.isNone = true := active.1
                    simp only [seen, Option.isNone_some, Bool.false_eq_true] at isNone
              have allowed : PqxdhDeploymentSecrecy.Admissible
                  (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) := of_decide_eq_true active.2
              obtain ⟨snapshot, singleton, bills⟩ :=
                RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.first_test cfg rootIndex target world stop direction position
                  bit serverKid bounds handle left right before coherent (waiting active.1) noTest allowed result reached
              constructor
              · intro absent
                rw [singleton] at absent
                cases absent
              · intro located
                obtain ⟨other, present, fields⟩ := located
                rw [singleton, List.head?_cons] at present
                cases present
                have quiet := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCapture.bill_escape
                  (.inl (.inr (.test handle left right))) before result.2 (bills fields)
                have impossible : true = false := marked.symm.trans quiet
                cases impossible


/-- Every actual outer record query preserves coherence, waiting and the original sticky escape/head exclusion together. -/
theorem query (bit : Bool) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Domain)
    (before : FlatState n source P KemSK) (held : Inv direction position before)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Range query ×
      FlatState n source P KemSK)
    (reached : result ∈ support ((recordFlat cfg rootIndex target world stop direction position
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit) serverKid bounds query).run before)) :
    Inv direction position result.2 := by
  have execution := RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_result
    (innerFlat cfg rootIndex target world stop direction position
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit) serverKid bounds)
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before result reached
  have coherent := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.record_joint cfg rootIndex target
    world stop direction position (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit)
    serverKid bounds query before held.1 result reached
  let words := wordWith cfg rootIndex target world stop direction position
    (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
  have inner : (result.1, result.2.1) ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit)
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto
        serverKid bounds (some target.2.val)) words query).run before.1) := execution.1
  have waiting := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.client_waiting words
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit)
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto
    serverKid bounds (some target.2.val) query before.1 held.2.1 (result.1, result.2.1) inner
  have appended := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.client_prefix words
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit)
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto
    serverKid bounds (some target.2.val) query before.1 (result.1, result.2.1) inner
  refine ⟨coherent, waiting, ?_⟩
  intro flagged
  by_cases prior : before.2 = true
  · exact head_safe_prefix direction position before.1.1.snapshots result.2.1.1.snapshots
      (held.2.2 prior).1 (held.2.2 prior).2 appended
  · have oldFalse : before.2 = false := Bool.of_not_eq_true prior
    have sticky := execution.2
    rw [oldFalse, Bool.false_or] at sticky
    have marked : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before.1 result.2.1 = true :=
      sticky.symm.trans flagged
    exact escaped_head cfg rootIndex target world stop direction position bit serverKid bounds query before.1
      held.1 held.2.1 (result.1, result.2.1) execution.1 marked


/-- One invariant lift covers the complete original adaptive record program and the same full counted Word state. -/
theorem program (bit : Bool) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) A)
    (before : FlatState n source P KemSK) (held : Inv direction position before)
    (result : A × FlatState n source P KemSK)
    (reached : result ∈ support ((simulateQ (recordFlat cfg rootIndex target world stop direction position
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit) serverKid bounds) work).run before)) :
    Inv direction position result.2 :=
  OracleComp.simulateQ_run_preservesInv _ (Inv direction position)
    (fun next state entered actual called => query cfg rootIndex target world stop direction position
      bit serverKid bounds next state entered actual called) work before held result reached

/-- The same initialized Ready and actual result projection internally supply the invariant; no physical startup or caller invariant certificate is needed. -/
theorem run_ready [PublicWrapperPlatform.Material] [PublicWrapperPlatform.Platform] [AdapterInitEdPrimitive.Operations]
    (bit : Bool) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) A)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
    (result : (A × RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK) × Bool)
    (reached : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.runReady cfg rootIndex target
      world stop direction position (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit)
      serverKid bounds work previous ready)) : HeadAt direction position result.1.2.snapshots → result.2 = false := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.runReady, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have held := program (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial)
    rootIndex target world stop direction position bit serverKid bounds work
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready)
    (initial direction position previous ready) actual called
  intro located
  exact selected_safe direction position actual.2 held located

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

open Classical in
noncomputable def eligibleResult {source : RegistrationNativeMldsa.Source} {KemSK A : Type}
    (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool)
    (target : Session budget) (direction : Direction) (depth : Nat) (winning : Bool)
    (result : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult source KemSK A) : Bool :=
  match result with
  | none => false
  | some packet => RecordEvent.ok crypto budget filter guess target winning packet.1.2 &&
      decide (RecordEvent.position crypto budget packet.1.2 = some (direction, depth))

/-- The selected-site result projection retains the same final client and sticky escape flag. -/
private def ResultSafe {source : RegistrationNativeMldsa.Source} {KemSK A : Type}
    (direction : Direction) (depth : Nat)
    (result : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult source KemSK A × Bool) : Prop :=
  match result.1 with
  | none => True
  | some packet => RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.HeadAt direction depth packet.1.2.2.snapshots →
      result.2 = false

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Rng Error A : Type} {base : OracleSpec I}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := Rng) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (identityIndex : Nat) (identifier : U64) (rng : Rng) (previous : P)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) A)
variable (index : Fin (budget.accept + budget.finish)) (direction : Direction) (depth : Nat)

/-- The former test_slot target, represented by the accepted flat run and exact original public eligibility selectors. -/
def TestSlotTarget (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) : Prop :=
  ∀ (bit winning : Bool)
    (result : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult source KemSK A × Bool),
    result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealRun (n := n)
      configuration target identityIndex identifier rng previous bounds adversary index direction depth bit) →
    eligibleResult setup.source.crypto budget filter guess target direction depth winning result.1 = true →
    result.2 = false


private theorem runWith_safe (bit : Bool)
    (result : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult source KemSK A × Bool)
    (reached : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.runWith (n := n)
      configuration target identityIndex identifier rng previous bounds adversary index direction depth
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit))) : ResultSafe direction depth result := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.runWith, mem_support_bind_iff] at reached
  obtain ⟨actual, _, continued⟩ := reached
  cases returned : actual.val.1.ready with
  | none =>
      simp only [returned, support_pure, Set.mem_singleton_iff] at continued
      subst result
      trivial
  | some ready =>
      simp only [returned, mem_support_bind_iff] at continued
      obtain ⟨prepared, _, world, _, completed⟩ := continued
      simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slotRun, support_map] at completed
      obtain ⟨actualRun, called, rfl⟩ := completed
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.run_ready
        (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n) configuration
          ready.initial.created ready.initial.credential target prepared)
        index.val target world (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction depth)
        direction depth bit ready.initial.public.serverKeyId bounds (adversary ready.initial.public) previous ready actualRun called


/-- The original supported record ideal never escapes when its actual eligible head selects the chosen cell, for either fixed bit and either winning flag. -/
theorem test_slot_all (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) :
    TestSlotTarget (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess := by
  intro bit winning result reached eligible
  have safe := runWith_safe (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth bit result reached
  cases returned : result.1 with
  | none =>
      simp only [eligibleResult, returned, Bool.false_eq_true] at eligible
  | some packet =>
      have both : (RecordEvent.ok setup.source.crypto budget filter guess target winning packet.1.2 &&
          decide (RecordEvent.position setup.source.crypto budget packet.1.2 = some (direction, depth))) = true := by
        simpa only [eligibleResult, returned] using eligible
      have pieces := Bool.and_eq_true_iff.mp both
      have located : RecordEvent.position setup.source.crypto budget packet.1.2 = some (direction, depth) :=
        of_decide_eq_true pieces.2
      rw [ResultSafe, returned] at safe
      exact safe (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.eligible_head setup.source.crypto budget
        filter guess target winning direction depth packet.1.2 pieces.1 located)

/-- Binding test_slot at every required noninitial cell, retaining all original zero-seal refusals and introducing no admission, success or caller invariant premise. -/
theorem test_slot (_hcell : (direction, depth) ≠ (.serverToBeacon, 0))
    (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) (bit winning : Bool)
    (result : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult source KemSK A × Bool)
    (reached : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealRun (n := n)
      configuration target identityIndex identifier rng previous bounds adversary index direction depth bit))
    (eligible : eligibleResult setup.source.crypto budget filter guess target direction depth winning result.1 = true) :
    result.2 = false :=
  test_slot_all (n := n) configuration target identityIndex identifier rng previous bounds adversary index direction depth
    filter guess bit winning result reached eligible

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.Inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.Inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.initial

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.initial includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_initial,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.waiting_initial]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.selected_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.selected_safe

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.selected_safe includes [
  Bool.of_not_eq_true]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.query

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.query includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.record_joint,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.client_waiting]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.query,
  OracleComp.simulateQ_run_preservesInv]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.run_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.run_ready

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.run_ready includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.initial]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.eligibleResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.eligibleResult

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.eligibleResult includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.ok,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.TestSlotTarget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.TestSlotTarget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.test_slot_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.test_slot_all

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.test_slot_all includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInvariant.run_ready,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.eligible_head]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.test_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.test_slot

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.test_slot includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.test_slot_all]
