-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord

/-! Stateful slot, counter and CTX interpretation retain the actual Word result. Supported interpreted replies already belong to the original Word computation, so its operational peer floor and exact public pre-query view survive independently of the external interpreter state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec StateG lowG readG readK scopeG)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (wordWith innerWith innerFlat recordFlat CoreState AdversarySpec)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts escape_query)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger (ledgerGWith ledgerLowGWith originalHandlerWith)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH SnapFloor FloorR server_table after_low)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I T J K A S : Type}
variable {base : OracleSpec I} {upperSpec : OracleSpec J} {lowerSpec : OracleSpec K}

private theorem original_support (implementation : QueryImpl upperSpec (StateT S (OracleComp lowerSpec)))
    (work : OracleComp upperSpec A) (before : S) (result : A × S)
    (reached : result ∈ support ((simulateQ implementation work).run before)) : result.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset implementation work before
  change result.1 ∈ support (Prod.fst <$> (simulateQ implementation work).run before)
  rw [support_map]
  exact ⟨result, reached, rfl⟩

variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
variable (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)

/-- The actual interpreted Word retains its Server floor for every external CTX implementation. -/
theorem word_floor (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK × (Nat × T)) (held : ServerFloorH before.1.1.1)
    (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query ×
      (State n source P KemSK × (Nat × T)))
    (reached : result ∈ support ((wordWith cfg rootIndex target world stop direction ordinal implementation query).run before)) :
    ServerFloorH result.2.1.1.1 := by
  rcases before with ⟨word, lower⟩
  rw [wordWith, stack_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord.word_floor cfg rootIndex target query word held actual.1
    (original_support _ _ lower actual called)

/-- The actual interpreted public view is the original masked entering Word view. -/
theorem view_reply (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (before : State n source P KemSK × (Nat × T))
    (result : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle ×
      (State n source P KemSK × (Nat × T)))
    (reached : result ∈ support ((wordWith cfg rootIndex target world stop direction ordinal implementation .view).run before)) :
    result.1 = view (maskNative before.1.1.1) := by
  rcases before with ⟨word, lower⟩
  rw [wordWith, stack_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have actualReply := original_support _ _ lower actual called
  simp only [Component.wordQueries, Component.viewWord, Component.cellWork, viewQuery, StateT.run,
    simulateQ_pure] at actualReply
  exact congrArg Prod.fst actualReply

/-- Actual low callbacks retain both floors and record the original public view taken before the low query. -/
theorem low_floor (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle) (currentScope : Option Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.CoreState n source P KemSK T)
    (held : ServerFloorH before.2.1.1.1 ∧ SnapFloor before.1)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query ×
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.CoreState n source P KemSK T)
    (reached : result ∈ support ((stack (lowG lastOf currentScope)
      (wordWith cfg rootIndex target world stop direction ordinal implementation) query).run before)) :
    ServerFloorH result.2.2.1.1.1 ∧ SnapFloor result.2.1 := by
  rcases before with ⟨client, word⟩
  rw [stack_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  simp only [lowG, StateT.run, simulateQ_bind, simulateQ_spec_query, simulateQ_pure] at called
  change actual ∈ support ((do
    let currentView ← wordWith cfg rootIndex target world stop direction ordinal implementation .view
    let last ← wordWith cfg rootIndex target world stop direction ordinal implementation (.low currentView.parsed query)
    pure (last.1, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG lastOf currentScope
      query last.1 last.2 currentView client)).run word) at called
  simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at called
  obtain ⟨seen, seenRun, after, afterRun, returned⟩ := called
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst actual
  have seenFloor := word_floor cfg rootIndex target world stop direction ordinal implementation .view word held.1 seen seenRun
  have afterFloor := word_floor cfg rootIndex target world stop direction ordinal implementation
    (.low seen.1.parsed query) seen.2 seenFloor after afterRun
  constructor
  · exact afterFloor
  · have originalView := view_reply cfg rootIndex target world stop direction ordinal implementation word seen seenRun
    rw [originalView]
    apply after_low lastOf currentScope query after.1.1 after.1.2 (maskNative word.1.1.1) client _ held.2
    apply (server_table _).mpr
    exact (server_table word.1.1.1).mp held.1

private theorem mapped_word (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (change : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query → A)
    (before : State n source P KemSK × (Nat × T)) (held : ServerFloorH before.1.1.1)
    (result : A × (State n source P KemSK × (Nat × T)))
    (reached : result ∈ support ((change <$> wordWith cfg rootIndex target world stop direction ordinal implementation query).run before)) :
    ServerFloorH result.2.1.1.1 := by
  rw [StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact word_floor cfg rootIndex target world stop direction ordinal implementation query before held actual called

private theorem pure_client (value : A) (client : StateG CellService.Handle source KemSK) (snap : SnapFloor client)
    (word : State n source P KemSK × (Nat × T)) (held : ServerFloorH word.1.1.1)
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (result : (A × StateG CellService.Handle source KemSK) × (State n source P KemSK × (Nat × T)))
    (reached : result ∈ support ((simulateQ (wordWith cfg rootIndex target world stop direction ordinal implementation)
      (pure (value, client))).run word)) : ServerFloorH result.2.1.1.1 ∧ SnapFloor result.1.2 := by
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact ⟨held, snap⟩

private theorem read_tail (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (client : StateG CellService.Handle source KemSK) (snap : SnapFloor client)
    (word : State n source P KemSK × (Nat × T)) (held : ServerFloorH word.1.1.1)
    (reply : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
      StateG CellService.Handle source KemSK) × (State n source P KemSK × (Nat × T)))
    (reached : result ∈ support ((simulateQ (wordWith cfg rootIndex target world stop direction ordinal implementation)
      (readK refused request client reply)).run word)) : ServerFloorH result.2.1.1.1 ∧ SnapFloor result.1.2 := by
  cases reply with
  | policy => exact pure_client cfg rootIndex target world stop direction ordinal _ {client with flag := true} snap word held implementation result reached
  | stopped => exact pure_client cfg rootIndex target world stop direction ordinal _ {client with flag := true} snap word held implementation result reached
  | value value => exact pure_client cfg rootIndex target world stop direction ordinal _ {client with history := RegistrationNativePlatformPublicAdapterLiveDisclosure.note request value client.history} snap word held implementation result reached
  | kem optional =>
      cases optional with
      | none =>
          simp only [readK, pure_bind] at reached
          exact pure_client cfg rootIndex target world stop direction ordinal _ {client with history := RegistrationNativePlatformPublicAdapterLiveDisclosure.note request none client.history} snap word held implementation result reached
      | some handle =>
          by_cases denied : refused = some handle
          · simp only [readK, denied, ↓reduceIte, pure_bind] at reached
            exact pure_client cfg rootIndex target world stop direction ordinal _ {client with history := RegistrationNativePlatformPublicAdapterLiveDisclosure.note request none client.history} snap word held implementation result reached
          · simp only [readK, denied, ↓reduceIte, bind_pure_comp, simulateQ_map,
              StateT.run_map, support_map] at reached
            obtain ⟨actual, called, rfl⟩ := reached
            change actual ∈ support (((Option.map RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.kem) <$>
              wordWith cfg rootIndex target world stop direction ordinal implementation (.kem handle)).run word) at called
            exact ⟨mapped_word cfg rootIndex target world stop direction ordinal implementation (.kem handle)
              (Option.map RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret.kem) word held actual called, snap⟩

/-- The actual live-read branch retains snapshots and preserves the reached Word floor through all policy and optional KEM replies. -/
theorem read_floor (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.CoreState n source P KemSK T)
    (held : ServerFloorH before.2.1.1.1 ∧ SnapFloor before.1)
    (result : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.CoreState n source P KemSK T)
    (reached : result ∈ support ((stack (A := (RegistrationNativePlatformPublicAdapterLiveDisclosure.Request →ₒ Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK)))
      (fun request => readG refused request)
      (wordWith cfg rootIndex target world stop direction ordinal implementation) request).run before)) :
    ServerFloorH result.2.2.1.1.1 ∧ SnapFloor result.2.1 := by
  rcases before with ⟨client, word⟩
  rw [stack_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  simp only [readG, StateT.run] at called
  change actual ∈ support ((do
    let reply ← wordWith cfg rootIndex target world stop direction ordinal implementation
      (.read client.ledger.ledger.transcript request)
    simulateQ (wordWith cfg rootIndex target world stop direction ordinal implementation)
      (readK refused request client reply)).run word) at called
  simp only [StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨middle, asked, continued⟩ := called
  have actualFloor := word_floor cfg rootIndex target world stop direction ordinal implementation
    (.read client.ledger.ledger.transcript request) word held.1 middle asked
  exact read_tail cfg rootIndex target world stop direction ordinal implementation refused request client held.2
    middle.2 actualFloor middle.1 actual continued

private theorem low_program (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle) (currentScope : Option Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : CoreState n source P KemSK T) (held : ServerFloorH before.2.1.1.1 ∧ SnapFloor before.1)
    (result : A × CoreState n source P KemSK T)
    (reached : result ∈ support ((simulateQ (stack (lowG lastOf currentScope)
      (wordWith cfg rootIndex target world stop direction ordinal implementation)) work).run before)) :
    ServerFloorH result.2.2.1.1.1 ∧ SnapFloor result.2.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, asked, continued⟩ := reached
      exact ih middle.1 middle.2
        (low_floor cfg rootIndex target world stop direction ordinal implementation lastOf currentScope query before held middle asked)
        result continued

private theorem low_interpreted_program (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (lastOf : List (Option CellService.Handle) → Option CellService.Handle) (currentScope : Option Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (client : StateG CellService.Handle source KemSK) (word : State n source P KemSK × (Nat × T))
    (held : ServerFloorH word.1.1.1 ∧ SnapFloor client)
    (result : (A × StateG CellService.Handle source KemSK) × (State n source P KemSK × (Nat × T)))
    (reached : result ∈ support ((simulateQ (wordWith cfg rootIndex target world stop direction ordinal implementation)
      ((simulateQ (lowG lastOf currentScope) work).run client)).run word)) :
    ServerFloorH result.2.1.1.1 ∧ SnapFloor result.1.2 := by
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact low_program cfg rootIndex target world stop direction ordinal implementation lastOf currentScope work
    (client, word) held actual called

/-- The actual arbitrary-draw ledger and live-read handler preserve both floors with every concrete Word callback supplied internally. -/
theorem inner_floor (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : (AdversarySpec source KemSK).Domain)
    (before : CoreState n source P KemSK T) (held : ServerFloorH before.2.1.1.1 ∧ SnapFloor before.1)
    (result : (AdversarySpec source KemSK).Range query × CoreState n source P KemSK T)
    (reached : result ∈ support ((innerWith cfg rootIndex target world stop direction ordinal implementation
      draw serverKid bounds query).run before)) : ServerFloorH result.2.2.1.1.1 ∧ SnapFloor result.2.1 := by
  rcases before with ⟨client, word⟩
  rw [innerWith, stack_apply, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  cases query with
  | inl query =>
      simp only [ledgerGWith, ledgerLowGWith, StateT.run, simulateQ_bind, simulateQ_pure] at called
      change actual ∈ support ((do
        let reached ← simulateQ (wordWith cfg rootIndex target world stop direction ordinal implementation)
          ((simulateQ (lowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last (scopeG query client))
            ((originalHandlerWith draw cfg.setup.source.crypto
              (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
              serverKid bounds .P query).run client.ledger)).run client)
        pure (reached.1.1, {reached.2 with ledger := reached.1.2})).run word) at called
      simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at called
      obtain ⟨middle, executed, returned⟩ := called
      simp only [support_pure, Set.mem_singleton_iff] at returned
      subst actual
      exact low_interpreted_program cfg rootIndex target world stop direction ordinal implementation
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last (scopeG query client) _ client word held middle executed
  | inr request =>
      apply read_floor cfg rootIndex target world stop direction ordinal implementation (some target.2.val)
        request (client, word) held
      rw [stack_apply, support_map]
      exact ⟨actual, called, rfl⟩

/-- Every actual flattened record query preserves the proved native and snapshot floors for every ledger draw. -/
theorem floor_step (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : (AdversarySpec source KemSK).Domain)
    (before : CoreState n source P KemSK (RandomState × Counts) × Bool) (held : FloorR before)
    (result : (AdversarySpec source KemSK).Range query × (CoreState n source P KemSK (RandomState × Counts) × Bool))
    (reached : result ∈ support ((recordFlat cfg rootIndex target world stop direction ordinal draw serverKid bounds query).run before)) :
    FloorR result.2 := by
  have actual : (result.1, result.2.1) ∈ support ((innerFlat cfg rootIndex target world stop direction ordinal
      draw serverKid bounds query).run before.1) := by
    rw [← escape_query (innerFlat cfg rootIndex target world stop direction ordinal draw serverKid bounds)
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape query before, support_map]
    exact ⟨result, reached, rfl⟩
  exact inner_floor cfg rootIndex target world stop direction ordinal
    (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)
    draw serverKid bounds query before.1 held (result.1, result.2.1) actual

/-- Every adaptive actual flattened record program retains both floors from any entering state that has them. -/
theorem run_floor (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (work : OracleComp (AdversarySpec source KemSK) A)
    (before : CoreState n source P KemSK (RandomState × Counts) × Bool) (held : FloorR before)
    (result : A × (CoreState n source P KemSK (RandomState × Counts) × Bool))
    (reached : result ∈ support ((simulateQ (recordFlat cfg rootIndex target world stop direction ordinal draw serverKid bounds) work).run before)) :
    FloorR result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, asked, continued⟩ := reached
      exact ih middle.1 middle.2
        (floor_step cfg rootIndex target world stop direction ordinal draw serverKid bounds query before held middle asked)
        result continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.word_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.word_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.word_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord.word_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.view_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.view_reply

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.view_reply excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWord.word_floor]


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.low_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.low_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.low_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.after_low]


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.read_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.read_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.read_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.word_floor]


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.inner_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.inner_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.inner_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.low_floor,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.read_floor]


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.floor_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.floor_step

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.floor_step includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.inner_floor]


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.run_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.run_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.run_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.floor_step]
