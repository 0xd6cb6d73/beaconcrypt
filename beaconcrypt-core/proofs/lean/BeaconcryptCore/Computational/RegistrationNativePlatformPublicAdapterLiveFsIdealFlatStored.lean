-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist

/-! A fixed-bit draw still performs its real coin, but every first test stores only the supplied bit. Existing tests retain that same bit through every later command. These local facts are transported through the actual native compiler, client commit, lower interpretation and complete adaptive run. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored
open PqxdhDeploymentSecrecy (Ledger TestState Admissible)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger (ledgerImplWith drawConst)
variable {Reader Response : Type}

/-- Every present test session carries the same supplied fixed bit. -/
def Stored (bit : Bool) (ledger : Ledger) : Prop :=
  ∀ session, ledger.test = some session → session.bit = bit

/-- The literal fixed-bit ledger retains the supplied bit for every supported reply, including failed sends. -/
theorem ledger_stored (bit : Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : PqxdhDeploymentInterface.FullSpec.Domain) (before : Ledger)
    (held : Stored bit before) (result : PqxdhDeploymentInterface.FullSpec.Range query × Ledger)
    (reached : result ∈ support ((ledgerImplWith (drawConst bit) crypto codec serverKid bounds query).run before)) :
    Stored bit result.2 := by
  classical
  cases query with
  | inl core =>
      simp only [ledgerImplWith, StateT.run, support_map] at reached
      obtain ⟨answer, _, rfl⟩ := reached
      exact held
  | inr secrecy =>
      cases secrecy with
      | test handle left right =>
          by_cases allowed : Admissible left right
          · cases phase : before.test with
            | none =>
                simp only [ledgerImplWith, StateT.run, ite_eq_left allowed, phase, drawConst,
                  support_bind, support_map, Set.mem_iUnion, Set.mem_image, exists_prop,
                  support_pure, Set.mem_singleton_iff] at reached
                obtain ⟨chosen, ⟨coin, _, rfl⟩, answer, _, rfl⟩ := reached
                intro session present
                cases present
                rfl
            | some session =>
                by_cases same : PqxdhDeploymentSecrecy.SameSession crypto codec serverKid
                  before.transcript session.first handle
                · simp only [ledgerImplWith, StateT.run, ite_eq_left allowed, phase, ite_eq_left same,
                    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at reached
                  obtain ⟨answer, _, rfl⟩ := reached
                  intro stored present
                  cases present
                  exact held session phase
                · simp only [ledgerImplWith, StateT.run, ite_eq_left allowed, phase, ite_eq_right same,
                    support_pure, Set.mem_singleton_iff] at reached
                  subst result
                  exact held
          · simp only [ledgerImplWith, StateT.run, ite_eq_right allowed, support_pure,
              Set.mem_singleton_iff] at reached
            subst result
            exact held
      | fresh handle length =>
          by_cases fits : bounds.min ≤ length ∧ length ≤ bounds.max
          · simp only [ledgerImplWith, StateT.run, ite_eq_left fits, support_bind, support_pure,
              Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at reached
            obtain ⟨message, _, answer, _, rfl⟩ := reached
            exact held
          · simp only [ledgerImplWith, StateT.run, ite_eq_right fits, support_pure,
              Set.mem_singleton_iff] at reached
            subst result
            exact held

private theorem map_result {J A B : Type} {spec : OracleSpec J}
    (f : A → B) (work : OracleComp spec A) (result : B)
    (reached : result ∈ support (f <$> work)) :
    ∃ actual ∈ support work, f actual = result := by
  simpa only [support_map, Set.mem_image] using reached

private theorem source_result {J K A : Type} {spec : OracleSpec J} {lower : OracleSpec K}
    (implementation : QueryImpl spec (OracleComp lower)) (work : OracleComp spec A)
    (result : A) (reached : result ∈ support (simulateQ implementation work)) :
    result ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value =>
      simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using reached
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, support_bind,
        Set.mem_iUnion, exists_prop] at reached ⊢
      obtain ⟨answer, _, continued⟩ := reached
      exact ⟨answer, mem_support_query query answer, ih answer continued⟩

/-- The actual public mode adapter and low compiler retain that same ledger bit. -/
theorem original_stored (bit : Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : RegistrationNativeLedger.State) (held : Stored bit before.ledger)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × RegistrationNativeLedger.State)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith
      (drawConst bit) crypto codec serverKid bounds .P query).run before)) :
    Stored bit result.2.ledger := by
  cases query with
  | inl core =>
      rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.core_run] at reached
      obtain ⟨answer, _, rfl⟩ := map_result _ _ result reached
      exact held
  | inr secrecy =>
      rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.secrecy_run] at reached
      obtain ⟨actual, called, rfl⟩ := map_result _ _ result reached
      exact ledger_stored bit crypto codec serverKid bounds _ before.ledger held actual
        (source_result _ _ actual called)

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VSpec lowG scopeG)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger (ledgerGWith)
variable {Root ObsT T : Type} {source : RegistrationNativeMldsa.Source} {KemSK : Type}
local notation "codecP" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-- Actual public queries commit their returned ledger; real live reads preserve that same ledger bit. -/
theorem client_stored (bit : Bool) (lastOf : ObsT → Option Root)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat)
    (implementation : QueryImpl (VSpec Root ObsT source KemSK) (StateT T ProbComp))
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P).Domain)
    (before : StateG Root source KemSK × T) (held : Stored bit before.1.ledger.ledger)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P).Range query × (StateG Root source KemSK × T))
    (reached : result ∈ support
      ((stack (ledgerGWith (drawConst bit) lastOf crypto serverKid bounds refused) implementation query).run before)) :
    Stored bit result.2.1.ledger.ledger := by
  cases query with
  | inl publicQuery =>
      change result ∈ support ((stack
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith
          (drawConst bit) lastOf crypto serverKid bounds) implementation publicQuery).run before) at reached
      rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run] at reached
      obtain ⟨actual, called, rfl⟩ := map_result _ _ result reached
      apply original_stored bit crypto codecP serverKid bounds publicQuery before.1.ledger held actual.1
      apply OracleComp.support_simulateQ_run'_subset
        (stack (lowG lastOf (scopeG publicQuery before.1)) implementation) _ before
      rw [StateT.run'_eq, support_map]
      exact ⟨actual, called, rfl⟩
  | inr request =>
      rw [stack_apply] at reached
      obtain ⟨actual, called, rfl⟩ := map_result _ _ result reached
      have frame := RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.read_ledger_frame
        refused request implementation before.1 before.2 actual called
      change Stored bit actual.1.2.ledger.ledger
      rw [frame]
      exact held

open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore
  (CoreState AdversarySpec wordWith innerFlat recordFlat escape)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts escape_result)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open BeaconcryptCore.Refinement
variable {n : Nat} {P E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
local notation "S" => CoreState n source P KemSK (RandomState × Counts)

/-- The complete actual counted query and its escape stamp preserve the stored fixed bit. -/
theorem record_stored (bit : Bool) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (AdversarySpec source KemSK).Domain) (before : S × Bool)
    (held : Stored bit before.1.1.ledger.ledger)
    (result : (AdversarySpec source KemSK).Range query × (S × Bool))
    (reached : result ∈ support ((recordFlat cfg rootIndex target world stop direction ordinal
      (drawConst bit) serverKid bounds query).run before)) :
    Stored bit result.2.1.1.ledger.ledger := by
  have actual := (escape_result (innerFlat cfg rootIndex target world stop direction ordinal
    (drawConst bit) serverKid bounds) escape query before result reached).1
  exact client_stored bit RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
    cfg.setup.source.crypto serverKid bounds (some target.2.val)
    (wordWith cfg rootIndex target world stop direction ordinal
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto))
    query before.1 held (result.1, result.2.1) actual

/-- Every supported adaptive fixed-bit record run retains the same stored bit. -/
theorem program_stored {A : Type} (bit : Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (program : OracleComp (AdversarySpec source KemSK) A)
    (before : S × Bool) (held : Stored bit before.1.1.ledger.ledger)
    (result : A × (S × Bool))
    (reached : result ∈ support ((simulateQ (recordFlat cfg rootIndex target world stop direction ordinal
      (drawConst bit) serverKid bounds) program).run before)) :
    Stored bit result.2.1.1.ledger.ledger := by
  induction program using OracleComp.inductionOn generalizing before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        support_bind, Set.mem_iUnion, exists_prop] at reached
      obtain ⟨actual, called, continued⟩ := reached
      exact ih actual.1 actual.2
        (record_stored cfg rootIndex target world stop direction ordinal bit serverKid bounds
          query before held actual called) continued

omit primitive in
/-- The literal original empty ledger already satisfies the fixed-bit invariant for either bit. -/
theorem stored_empty (bit : Bool) : Stored bit Ledger.empty := by
  intro session present
  cases present

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.Stored' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.Stored

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.ledger_stored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.ledger_stored

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.original_stored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.original_stored

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.client_stored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.client_stored

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.record_stored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.record_stored

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.program_stored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.program_stored

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.stored_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.stored_empty

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.Stored excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.ledger_stored excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.original_stored includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.ledger_stored, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.secrecy_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.client_stored includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.original_stored, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstTest.read_ledger_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.record_stored includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.client_stored, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_result]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.program_stored includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.record_stored]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStored.stored_empty excludes [simulateQ]
