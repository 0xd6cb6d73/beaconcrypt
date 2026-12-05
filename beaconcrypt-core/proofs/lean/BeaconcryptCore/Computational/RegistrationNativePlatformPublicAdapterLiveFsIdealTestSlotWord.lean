-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative

/-! The original private client and actual Word share one root/kernel invariant. Its low, read and ledger wrappers compose on the same supported reached states, before lowering through the original cell and Known services. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords (Coherent)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VSpec lowG afterLowG)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply stack_run)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A : Type} {base : OracleSpec I}
variable {budget : PqxdhDeploymentInterface.Budget}

private theorem map_apply {S B C : Type} (change : B → C)
    (work : StateT S (OracleComp ServiceSpec) B) (before : S) :
    (change <$> work) before = (fun actual => (change actual.1, actual.2)) <$> work before := by
  change (change <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- The actual client root table denotes the established sending lineage in its same native Word. -/
def Joint (before : StateG CellService.Handle source KemSK × State n source P KemSK) : Prop :=
  Coherent before.1 before.2.1.1

variable [primitive : AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

/-- One complete original low callback preserves the joint invariant after its actual pre-call view and private update. -/
theorem low (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : StateG CellService.Handle source KemSK × State n source P KemSK) (held : Joint before)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query ×
      (StateG CellService.Handle source KemSK × State n source P KemSK))
    (reached : result ∈ support ((stack (lowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope)
      (wordQueries cfg rootIndex target) query).run before)) : Joint result.2 := by
  rw [stack_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  simp only [lowG, StateT.run, simulateQ_bind, simulateQ_spec_query, simulateQ_pure] at called
  change actual ∈ support (do
    let viewed ← (wordQueries cfg rootIndex target .view).run before.2
    let answered ← (wordQueries cfg rootIndex target (.low viewed.1.parsed query)).run viewed.2
    pure ((answered.1.1, afterLowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
      scope query answered.1.1 answered.1.2 viewed.1 before.1), answered.2)) at called
  simp only [mem_support_bind_iff] at called
  obtain ⟨viewed, got, answered, ran, returned⟩ := called
  simp only [wordQueries, viewWord, cellWork, viewQuery, StateT.run, simulateQ_pure] at got
  subst viewed
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst actual
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.after_low cfg before.1 rootIndex (view (maskNative before.2.1.1)).parsed scope query
    ((maskNative before.2.1.1, before.2.1.2), before.2.2) held answered ran

/-- Arbitrary original low programs preserve the same joint client/Word invariant. -/
theorem low_program (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : StateG CellService.Handle source KemSK × State n source P KemSK) (held : Joint before)
    (result : A × (StateG CellService.Handle source KemSK × State n source P KemSK))
    (reached : result ∈ support ((simulateQ
      (stack (lowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope)
        (wordQueries cfg rootIndex target)) work).run before)) : Joint result.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query _ Joint
    (fun query state initial actual ran => low cfg rootIndex target scope query state initial actual ran)
    work before held result reached

/-- The actual ledger callback retains the same native/root association while committing its original reached ledger. -/
theorem ledger_low (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : StateG CellService.Handle source KemSK × State n source P KemSK) (held : Joint before)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query ×
      (StateG CellService.Handle source KemSK × State n source P KemSK))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith draw
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto serverKid bounds)
      (wordQueries cfg rootIndex target) query).run before)) : Joint result.2 := by
  rw [stack_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith,
    StateT.run, QueryImpl.mapStateTBase, bind_pure_comp, simulateQ_map, map_apply, support_map] at called
  obtain ⟨middle, ran, rfl⟩ := called
  let work := ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith draw cfg.setup.source.crypto
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    serverKid bounds .P query).run before.1.ledger)
  change middle ∈ support ((simulateQ (wordQueries cfg rootIndex target)
    ((simulateQ (lowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG query before.1)) work).run before.1)).run before.2) at ran
  rw [stack_run, support_map] at ran
  obtain ⟨full, executed, rfl⟩ := ran
  exact low_program cfg rootIndex target _ _ before held full executed

private theorem word_program_old (client : StateG CellService.Handle source KemSK)
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (held : Coherent client before.1.1)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((simulateQ (wordQueries cfg rootIndex target) work).run before)) :
    Coherent client result.2.1.1 :=
  OracleComp.simulateQ_run_preserves_inv_of_query _ (fun state : State n source P KemSK => Coherent client state.1.1)
    (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.word_old cfg client rootIndex target)
    work before held result reached

omit primitive in
private theorem read_k_roots (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG CellService.Handle source KemSK)
    (decision : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × StateG CellService.Handle source KemSK)
    (reached : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK
      (ObsT := List (Option CellService.Handle)) refused request before decision)) : result.2.roots = before.roots := by
  cases decision with
  | policy =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, support_pure, Set.mem_singleton_iff] at reached
      subst result
      rfl
  | stopped =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, support_pure, Set.mem_singleton_iff] at reached
      subst result
      rfl
  | value reply =>
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, support_pure, Set.mem_singleton_iff] at reached
      subst result
      rfl
  | kem handle =>
      cases handle with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, pure_bind,
            support_pure, Set.mem_singleton_iff] at reached
          subst result
          rfl
      | some handle =>
          by_cases blocked : refused = some handle
          · simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, blocked, ite_true, pure_bind,
              support_pure, Set.mem_singleton_iff] at reached
            subst result
            rfl
          · simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK, blocked, ite_false,
              mem_support_bind_iff] at reached
            obtain ⟨secret, _, returned⟩ := reached
            simp only [support_pure, Set.mem_singleton_iff] at returned
            subst result
            rfl

omit primitive in
private theorem read_roots (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG CellService.Handle source KemSK)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) × StateG CellService.Handle source KemSK)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG
      (ObsT := List (Option CellService.Handle)) refused request).run before)) : result.2.roots = before.roots := by
  change result ∈ support ((liftM ((VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).query
    (.read before.ledger.ledger.transcript request)) : OracleComp
      (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK)) >>=
        RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK refused request before) at reached
  obtain ⟨decision, _, continued⟩ := OracleComp.mem_support_bind_peel _ _ reached
  exact read_k_roots refused request before decision result continued

/-- The original disclosure callback keeps client roots and native kernels together, including its optional KEM pool reveal. -/
theorem read (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG CellService.Handle source KemSK × State n source P KemSK) (held : Joint before)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
      StateG CellService.Handle source KemSK) × State n source P KemSK)
    (reached : result ∈ support ((simulateQ (wordQueries cfg rootIndex target)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readG refused request).run before.1)).run before.2)) :
    Coherent result.1.2 result.2.1.1 := by
  have native := word_program_old cfg rootIndex target before.1 _ before.2 held result reached
  have raw := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.supported_program _ _ _ result reached
  have same := read_roots refused request before.1 result.1 raw
  intro owner info found selected
  rw [same] at found
  exact native owner info found selected

/-- The complete original fixed-draw ledger and disclosure query preserves the whole client/Word root invariant. -/
theorem query (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (query : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Domain)
    (before : StateG CellService.Handle source KemSK × State n source P KemSK) (held : Joint before)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Range query ×
      (StateG CellService.Handle source KemSK × State n source P KemSK))
    (reached : result ∈ support ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith draw
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto serverKid bounds refused)
      (wordQueries cfg rootIndex target) query).run before)) : Joint result.2 := by
  cases query with
  | inl query => exact ledger_low cfg rootIndex target draw serverKid bounds query before held result reached
  | inr request =>
      rw [stack_apply, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact read cfg rootIndex target refused request before held actual called

/-- The joint root/kernel invariant holds through arbitrary adaptive original client programs. -/
theorem program (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) A)
    (before : StateG CellService.Handle source KemSK × State n source P KemSK) (held : Joint before)
    (result : A × (StateG CellService.Handle source KemSK × State n source P KemSK))
    (reached : result ∈ support ((simulateQ (stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith draw
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto serverKid bounds refused)
      (wordQueries cfg rootIndex target)) work).run before)) : Joint result.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query _ Joint
    (fun request state initial actual ran => query cfg rootIndex target draw serverKid bounds refused request state initial actual ran)
    work before held result reached

/-- The actual empty initial client supplies the invariant internally for every entered native Word. -/
theorem run (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) A)
    (before : State n source P KemSK)
    (result : A × (StateG CellService.Handle source KemSK × State n source P KemSK))
    (reached : result ∈ support ((simulateQ (stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith draw
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto serverKid bounds refused)
      (wordQueries cfg rootIndex target)) work).run
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH, before))) : Joint result.2 :=
  program cfg rootIndex target draw serverKid bounds refused work
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH, before)
    (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_initial before.1.1) result reached

omit primitive in
private theorem interpreted_support {J K B : Type} {spec : OracleSpec J} {lower : OracleSpec K}
    (implementation : QueryImpl spec (OracleComp lower)) (work : OracleComp spec B)
    (result : B) (reached : result ∈ support (simulateQ implementation work)) : result ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure answer => simpa only [simulateQ_pure, support_pure] using reached
  | query_bind query next ih =>
      rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at reached
      obtain ⟨answer, _, continued⟩ := reached
      rw [mem_support_bind_iff]
      exact ⟨answer, mem_support_query query answer, ih answer continued⟩

/-- The actual cell/Known/lower composition retains the same whole client/Word invariant, with every lower state kept in its original association. -/
theorem inner_joint {T : Type}
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (position : Nat)
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.CoreState n source P KemSK T)
    (held : Joint (before.1, before.2.1))
    (result : A × RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.CoreState n source P KemSK T)
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerWith cfg rootIndex target world stop direction position
        implementation draw serverKid bounds) work).run before)) : Joint (result.2.1, result.2.2.1) := by
  let sourceWork := (simulateQ (stack
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerGWith draw
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto serverKid bounds (some target.2.val))
    (wordQueries cfg rootIndex target)) work).run (before.1, before.2.1)
  let evaluated := simulateQ (evaluateCells cfg.setup.source world stop direction position) sourceWork
  let lowered : ((A × (StateG CellService.Handle source KemSK × State n source P KemSK)) × Nat) × T :=
    (((result.1, (result.2.1, result.2.2.1)), result.2.2.2.1), result.2.2.2.2)
  have exactResult : lowered ∈ support ((simulateQ implementation ((simulateQ Known.compiler evaluated).run before.2.2.1)).run before.2.2.2) := by
    change lowered ∈ support ((simulateQ implementation ((simulateQ Known.compiler
      (simulateQ (evaluateCells cfg.setup.source world stop direction position) sourceWork)).run before.2.2.1)).run before.2.2.2)
    rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.inner_run, support_map]
    exact ⟨result, reached, rfl⟩
  have known : lowered.1 ∈ support ((simulateQ Known.compiler evaluated).run before.2.2.1) := by
    apply OracleComp.support_simulateQ_run'_subset implementation _ before.2.2.2
    rw [StateT.run'_eq, support_map]
    exact ⟨lowered, exactResult, rfl⟩
  have service : lowered.1.1 ∈ support evaluated := by
    apply OracleComp.support_simulateQ_run'_subset Known.compiler _ before.2.2.1
    rw [StateT.run'_eq, support_map]
    exact ⟨lowered.1, known, rfl⟩
  have raw := interpreted_support (evaluateCells cfg.setup.source world stop direction position) sourceWork lowered.1.1 service
  exact program cfg rootIndex target draw serverKid bounds (some target.2.val) work (before.1, before.2.1) held
    lowered.1.1 raw

/-- The actual empty initial client discharges the whole interpreted root invariant without a caller native, source or execution certificate. -/
theorem inner_initialized {T : Type}
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (position : Nat)
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) A)
    (before : State n source P KemSK) (next : Nat) (lower : T)
    (result : A × RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.CoreState n source P KemSK T)
    (reached : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerWith cfg rootIndex target world stop direction position
        implementation draw serverKid bounds) work).run
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH, (before, (next, lower))))) :
    Joint (result.2.1, result.2.2.1) :=
  inner_joint cfg rootIndex target implementation world stop direction position draw serverKid bounds work
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH, (before, (next, lower)))
    (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_initial before.1.1) result reached

/-- The actual outer record instrumentation preserves the whole native/root association and retains its exact counted lower state and escape coordinate. -/
theorem record_joint
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (position : Nat)
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.CoreState n source P KemSK
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.RandomState ×
        RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.Counts) × Bool)
    (held : Joint (before.1.1, before.1.2.1))
    (result : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Range query ×
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.CoreState n source P KemSK
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.RandomState ×
          RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.Counts) × Bool))
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.recordFlat cfg rootIndex target
      world stop direction position draw serverKid bounds query).run before)) :
    Joint (result.2.1.1, result.2.1.2.1) := by
  have actual := (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_result
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerFlat cfg rootIndex target world stop direction position draw serverKid bounds)
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before result reached).1
  apply inner_joint cfg rootIndex target
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
    world stop direction position draw serverKid bounds
    (liftM ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).query query) :
      OracleComp (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK)
        ((RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Range query))
    before.1 held (result.1, result.2.1)
  simpa only [simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.innerFlat] using actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.Joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.Joint


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.low

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.low includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.after_low]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.low_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.low_program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.low_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.low]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.ledger_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.ledger_low

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.ledger_low includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.low_program]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.read

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.read includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotNative.word_old]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.query

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.query includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.ledger_low]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.query]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.program]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.inner_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.inner_joint

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.inner_joint includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.inner_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.inner_initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.inner_initialized

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.inner_initialized includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.inner_joint]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.record_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.record_joint

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWord.record_joint includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escape_result]
