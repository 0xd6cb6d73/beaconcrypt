-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRawFinish
/-! Literal client bookkeeping surrounds the actual low callback with its original current view, snapshot and history updates. Complete product states and root observations remain intact. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG lowG afterLowG)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]

/-- The actual low client asks its original view, runs one low callback at that view's parsed ordinal, then retains both the reached H state and its original private bookkeeping. -/
theorem client_low_h_run (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget} (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (client : StateG CellService.Handle source KemSK) (before : StateH n source P KemSK) :
    (stack (lowG last scope) (wordH cfg rootIndex target) query).run (client, before) =
      let current := maskNativeH before.1.1
      (fun actual => (actual.1.1,
        (afterLowG last scope query actual.1.1 actual.1.2 (viewH current) client, actual.2))) <$>
        ((lowH cfg rootIndex current.parsedAccepts query).run ((current, before.1.2), before.2)) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [lowG, StateT.run, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, wordH]
  change (fun z : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × StateG CellService.Handle source KemSK) × StateH n source P KemSK =>
      (z.1.1, (z.1.2, z.2))) <$>
    ((do
      let view ← (viewQueryH : HM (n := n) (source := source) (P := P) (KemSK := KemSK)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle))
      let actual ← lowH cfg rootIndex view.parsed query
      pure (actual.1, afterLowG last scope query actual.1 actual.2 view client)).run before) = _
  rw [StateT.run_bind]
  simp only [viewQueryH, StateT.run, pure_bind]
  change (fun z : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × StateG CellService.Handle source KemSK) × StateH n source P KemSK =>
      (z.1.1, (z.1.2, z.2))) <$>
    (((lowH cfg rootIndex (maskNativeH before.1.1).parsedAccepts query).run
        ((maskNativeH before.1.1, before.1.2), before.2)) >>= fun actual =>
      pure ((actual.1.1, afterLowG last scope query actual.1.1 actual.1.2
        (viewH (maskNativeH before.1.1)) client), actual.2)) = _
  rw [bind_pure_comp, Functor.map_map]
  rfl

/-- Every supported actual low result lifts to its SAME complete product-state result, with the original snapshot and history bookkeeping. -/
theorem client_low_h_supported (cfg : Runtime n source P KemSK E base)
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget} (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (client : StateG CellService.Handle source KemSK) (before : StateH n source P KemSK)
    (actual : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) × StateH n source P KemSK)
    (supported : actual ∈ support (simulateQ cells ((lowH cfg rootIndex
      (maskNativeH before.1.1).parsedAccepts query).run ((maskNativeH before.1.1, before.1.2), before.2)))) :
    (actual.1.1, (afterLowG last scope query actual.1.1 actual.1.2
      (viewH (maskNativeH before.1.1)) client, actual.2)) ∈ support (simulateQ cells
      ((stack (lowG last scope) (wordH cfg rootIndex target) query).run (client, before))) := by
  rw [client_low_h_run, simulateQ_map, support_map]
  exact ⟨actual, supported, rfl⟩

omit [AdapterSealPrimitive.Operations] in
/-- An original ordinary ledger query writes its full native reply while returning the original public mode projection; the underlying source callback is unchanged. -/
theorem ledger_ordinary_run {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (before : RegistrationNativeLedger.State) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P
      (.inl (.inr command))).run before =
      (fun reply => (RegistrationNativeInterface.project .P
        (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command))) reply,
        RegistrationNativeLedger.record before
          ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command)), reply⟩)) <$>
        (RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr command) :
          OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec _) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler, QueryImpl.apply_compose,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper,
    RegistrationNativePlatformPublicAdapterInterface.modeAdapter, simulateQ_spec_query]
  change (simulateQ (RegistrationNativePlatformPublicAdapterLedgerCompile.lower.mapStateTBase
    (RegistrationNativeLedger.handler crypto codec serverKid bounds))
    (RegistrationNativeInterface.observeFull (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command))))).run before = _
  rw [RegistrationNativeInterface.observe_project, simulateQ_map, simulateQ_spec_query, StateT.run_map]
  change _ <$> simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
    ((fun reply => (reply, RegistrationNativeLedger.record before
      ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command)), reply⟩)) <$>
      (RegistrationNativeInterface.Spec.query (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command)) :
        OracleComp RegistrationNativeInterface.Spec _)) = _
  simp only [simulateQ_map, Functor.map_map]
  have lowered : simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower
      (RegistrationNativeInterface.Spec.query (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command)) :
        OracleComp RegistrationNativeInterface.Spec _) =
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr command) := by
    exact RegistrationNativePlatformPublicAdapterLedgerCompile.original (.inr command)
  rw [lowered]

omit [AdapterSealPrimitive.Operations] in
/-- The original ordinary client retains the complete low bookkeeping state and records the full reply in its own reached ledger. -/
theorem client_ordinary_free_run (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (client : StateG CellService.Handle source KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG last crypto serverKid bounds refused
      (.inl (.inl (.inr command)))).run client =
      (fun actual => (RegistrationNativeInterface.project .P
        (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command))) actual.1,
        {actual.2 with ledger := (RegistrationNativeLedger.record client.ledger
          ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command)), actual.1⟩)})) <$>
        ((lowG last none (.inl (.inr command))).run client) := by
  change (do
    let actual ← (simulateQ (lowG last none)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        serverKid bounds .P (.inl (.inr command))).run client.ledger)).run client
    pure (actual.1.1, {actual.2 with ledger := actual.1.2})) = _
  rw [ledger_ordinary_run]
  change (do
    let actual ← (simulateQ (lowG last none)
      ((fun reply : RegistrationNativePlatformPublicAdapterInterface.Spec.Range (.inr command) =>
        (RegistrationNativeInterface.project .P (.inl (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command))) reply,
          RegistrationNativeLedger.record client.ledger
            ⟨.inl (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)), reply⟩)) <$>
        (RegistrationNativePlatformPublicAdapterLowSpec.publicQuery (.inr command) :
          OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec _))).run client
    pure (actual.1.1, {actual.2 with ledger := actual.1.2})) = _
  rw [simulateQ_map]
  simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query, StateT.run_map]
  rw [bind_map_left, bind_pure_comp]
  rfl

/-- The literal ordinary ledger command surrounds the same actual low callback with its complete view, snapshot, history and full-reply ledger update, retaining every H effect. -/
theorem client_ordinary_h_run (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget} (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (client : StateG CellService.Handle source KemSK) (before : StateH n source P KemSK) :
    (stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG last cfg.setup.source.crypto serverKid bounds refused)
      (wordH cfg rootIndex target) (.inl (.inl (.inr command)))).run (client, before) =
      (fun actual => (RegistrationNativeInterface.project .P
        (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command))) actual.1.1,
        ({(afterLowG last none (.inl (.inr command)) actual.1.1 actual.1.2
          (viewH (maskNativeH before.1.1)) client) with ledger := (RegistrationNativeLedger.record client.ledger
            ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command)), actual.1.1⟩)}, actual.2))) <$>
        ((lowH cfg rootIndex (maskNativeH before.1.1).parsedAccepts (.inl (.inr command))).run
          ((maskNativeH before.1.1, before.1.2), before.2)) := by
  have compared := congrArg (fun work : OracleComp CellSpec
      (RegistrationNativePlatformPublicAdapterInterface.Spec.Range (.inr command) ×
        (StateG CellService.Handle source KemSK × StateH n source P KemSK)) =>
      (fun actual => (RegistrationNativeInterface.project .P
        (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command))) actual.1,
        ({actual.2.1 with ledger := (RegistrationNativeLedger.record client.ledger
          ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command)), actual.1⟩)}, actual.2.2))) <$> work)
    (client_low_h_run cfg rootIndex target none (.inl (.inr command)) client before)
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply, client_ordinary_free_run]
  change (fun z : (((RegistrationNativeInterface.ModeSpec .P).Range
      (.inl (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)))) ×
        StateG CellService.Handle source KemSK) × StateH n source P KemSK => (z.1.1, (z.1.2, z.2))) <$>
    (simulateQ (wordH cfg rootIndex target)
    ((fun actual : RegistrationNativePlatformPublicAdapterInterface.Spec.Range (.inr command) × StateG CellService.Handle source KemSK =>
      (RegistrationNativeInterface.project .P (.inl (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command))) actual.1,
        {actual.2 with ledger := (RegistrationNativeLedger.record client.ledger
          ⟨.inl (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)), actual.1⟩)})) <$>
      ((lowG last none (.inl (.inr command))).run client))).run before = _
  rw [simulateQ_map, StateT.run_map, Functor.map_map]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply,
    RegistrationNativePlatformPublicAdapterInterface.nativeCore, Functor.map_map] at compared
  convert compared using 1; rfl

/-- Any supported actual ordinary low result supplies the SAME public reply, reached ledger/client state and complete H effects of the original high callback. -/
theorem client_ordinary_h_supported (cfg : Runtime n source P KemSK E base)
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget} (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (client : StateG CellService.Handle source KemSK) (before : StateH n source P KemSK)
    (actual : (RegistrationNativePlatformPublicAdapterInterface.Spec.Range (.inr command) ×
      List (Option CellService.Handle)) × StateH n source P KemSK)
    (supported : actual ∈ support (simulateQ cells
      ((lowH cfg rootIndex (maskNativeH before.1.1).parsedAccepts (.inl (.inr command))).run
        ((maskNativeH before.1.1, before.1.2), before.2)))) :
    (RegistrationNativeInterface.project .P
      (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command))) actual.1.1,
      ({(afterLowG last none (.inl (.inr command)) actual.1.1 actual.1.2
        (viewH (maskNativeH before.1.1)) client) with ledger := (RegistrationNativeLedger.record client.ledger
          ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command)), actual.1.1⟩)}, actual.2)) ∈
      support (simulateQ cells
        ((stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG last cfg.setup.source.crypto serverKid bounds refused)
          (wordH cfg rootIndex target) (.inl (.inl (.inr command)))).run (client, before))) := by
  let transform : (RegistrationNativePlatformPublicAdapterInterface.Spec.Range (.inr command) ×
      List (Option CellService.Handle)) × StateH n source P KemSK →
      (RegistrationNativeInterface.ModeSpec .P).Range
        (.inl (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command))) ×
          (StateG CellService.Handle source KemSK × StateH n source P KemSK) := fun value =>
    (RegistrationNativeInterface.project .P
      (.inl (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command))) value.1.1,
      ({(afterLowG last none (.inl (.inr command)) value.1.1 value.1.2
        (viewH (maskNativeH before.1.1)) client) with ledger := (RegistrationNativeLedger.record client.ledger
          ⟨.inl (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)), value.1.1⟩)}, value.2))
  rw [client_ordinary_h_run]
  change transform actual ∈ support (simulateQ cells (transform <$>
    ((lowH cfg rootIndex (maskNativeH before.1.1).parsedAccepts (.inl (.inr command))).run
      ((maskNativeH before.1.1, before.1.2), before.2))))
  rw [simulateQ_map, support_map]
  exact ⟨actual, supported, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_low_h_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_low_h_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_low_h_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_low_h_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ledger_ordinary_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ledger_ordinary_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_ordinary_free_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_ordinary_free_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_ordinary_h_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_ordinary_h_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_ordinary_h_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.client_ordinary_h_supported
