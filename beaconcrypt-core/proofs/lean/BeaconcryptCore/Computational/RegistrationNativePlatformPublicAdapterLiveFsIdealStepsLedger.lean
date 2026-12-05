-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsViews
/-! Native transcript transport and original record phase laws retain every callback, source coin and reached state. The actual record handler remains unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VQuery VSpec afterLowG lowG scopeG)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The native transcript-only view retains the actual test state while erasing both raw transcripts to their public views. -/
def nativeLedgerView (before : RegistrationNativeLedger.State) :=
  (ledgerStateView before.ledger, before.transcript.map RegistrationNativeLedgerHiding.view)

/-- The existing native relation is exactly equality of this transcript-only projection. -/
theorem nativeLedgerView_eq (left right : RegistrationNativeLedger.State) :
    nativeLedgerView left = nativeLedgerView right ↔ RegistrationNativeLedgerHiding.StateRel left right := by
  simp only [nativeLedgerView, Prod.mk.injEq, ledgerStateView_eq, RegistrationNativeLedgerHiding.StateRel]

/-- The same actual entry can be appended without exposing either old raw transcript. -/
theorem native_record_view (left right : RegistrationNativeLedger.State)
    (same : nativeLedgerView left = nativeLedgerView right) (entry : RegistrationNativeInterface.Entry) :
    nativeLedgerView (RegistrationNativeLedger.record left entry) =
      nativeLedgerView (RegistrationNativeLedger.record right entry) := by
  have fields := same
  simp only [nativeLedgerView, ledgerStateView, Prod.mk.injEq] at fields
  obtain ⟨⟨legacy, test, fresh⟩, native⟩ := fields
  simp only [nativeLedgerView, ledgerStateView, RegistrationNativeLedger.record,
    List.map_append, legacy, test, fresh, native]

/-- The native ordinary callback retains its complete reply and projected ledger on the same free execution. -/
theorem native_forward_view {Reader Response : Type}
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : RegistrationNativeInterface.Spec.Domain)
    (left right : RegistrationNativeLedger.State) (same : nativeLedgerView left = nativeLedgerView right) :
    Prod.map id nativeLedgerView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith draw crypto codec serverKid bounds (.inl query)).run left =
      Prod.map id nativeLedgerView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith draw crypto codec serverKid bounds (.inl query)).run right := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith,
    StateT.run, Functor.map_map]
  congr 1
  funext reply
  exact congrArg (Prod.mk reply) (native_record_view left right same ⟨.inl query, reply⟩)

/-- The transcript-only legacy view has a fixed carrier, without a representative-state premise. -/
abbrev LedgerViewType := RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ViewType ledgerStateView

/-- The native secrecy wrapper commits both actual transcript views over the same legacy result. -/
theorem native_secrecy_view {Reader Response : Type}
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : PqxdhDeploymentInterface.Secrecy)
    (left right : RegistrationNativeLedger.State) (same : nativeLedgerView left = nativeLedgerView right) :
    Prod.map id nativeLedgerView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith draw crypto codec serverKid bounds (.inr query)).run left =
      Prod.map id nativeLedgerView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith draw crypto codec serverKid bounds (.inr query)).run right := by
  have legacy := legacy_ledger_view draw crypto codec serverKid bounds (.inr query) left.ledger right.ledger (congrArg Prod.fst same)
  have transported := congrArg (fun work => simulateQ RegistrationNativeLedger.legacyLift work) legacy
  simp only [simulateQ_map] at transported
  let publish (result : PqxdhDeploymentInterface.FullSpec.Range (.inr query) × LedgerViewType) :=
    (result.1, (result.2, left.transcript.map RegistrationNativeLedgerHiding.view ++
      [RegistrationNativeLedgerHiding.view ⟨.inr query, result.1⟩]))
  have mapped := congrArg (fun work => publish <$> work) transported
  have native := congrArg Prod.snd same
  change left.transcript.map RegistrationNativeLedgerHiding.view = right.transcript.map RegistrationNativeLedgerHiding.view at native
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith, StateT.run,
    nativeLedgerView, simulateQ_map, Functor.map_map, List.map_append, List.map_cons, List.map_nil,
    Prod.map_def, Function.comp_apply, id_eq, native, publish] using mapped

/-- Every actual native fixed-draw ledger callback factors both entering transcripts through their public views. -/
theorem native_ledger_view {Reader Response : Type}
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : RegistrationNativeInterface.FullSpec.Domain)
    (left right : RegistrationNativeLedger.State) (same : nativeLedgerView left = nativeLedgerView right) :
    Prod.map id nativeLedgerView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith draw crypto codec serverKid bounds query).run left =
      Prod.map id nativeLedgerView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith draw crypto codec serverKid bounds query).run right := by
  cases query with
  | inl core => exact native_forward_view draw crypto codec serverKid bounds core left right same
  | inr secrecy => exact native_secrecy_view draw crypto codec serverKid bounds secrecy left right same

/-- Exact projected query laws transport two source programs whose projected returned values are equal, on the same joint reached state. -/
theorem projected_program_map_congr {j S T A B : Type} {queries : OracleSpec j}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl queries (StateT S m)) (project : S → T)
    (one : ∀ q left right, project left = project right →
      Prod.map id project <$> (implementation q).run left = Prod.map id project <$> (implementation q).run right)
    (view : A → B) (workLeft workRight : OracleComp queries A) (programs : view <$> workLeft = view <$> workRight)
    (left right : S) (same : project left = project right) :
    Prod.map view project <$> (simulateQ implementation workLeft).run left =
      Prod.map view project <$> (simulateQ implementation workRight).run right := by
  classical
  let representative (value : T) : S := if found : ∃ state, project state = value then found.choose else left
  let projected : QueryImpl queries (StateT T m) := fun q value =>
    Prod.map id project <$> (implementation q).run (representative value)
  have retained (before : S) : project (representative (project before)) = project before := by
    dsimp only [representative]
    split_ifs with found
    · exact found.choose_spec
    · exact False.elim (found ⟨before, rfl⟩)
  have lowered : ∀ q before, Prod.map id project <$> (implementation q).run before =
      (projected q).run (project before) := fun q before =>
    one q before (representative (project before)) (retained before).symm
  have run_view (work : OracleComp queries A) (before : S) :
      Prod.map view project <$> (simulateQ implementation work).run before =
        (simulateQ projected (view <$> work)).run (project before) := by
    rw [simulateQ_map, StateT.run_map,
      ← OracleComp.map_run_simulateQ_eq_of_query_map_eq implementation projected project lowered work before,
      Functor.map_map]
    rfl
  rw [run_view, run_view, programs, same]

/-- Exact projected query laws lift through a shared adaptive program without requiring a source representative from the caller. -/
theorem projected_program_congr {j S T A : Type} {queries : OracleSpec j}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl queries (StateT S m)) (project : S → T)
    (one : ∀ q left right, project left = project right →
      Prod.map id project <$> (implementation q).run left = Prod.map id project <$> (implementation q).run right)
    (work : OracleComp queries A) (left right : S) (same : project left = project right) :
    Prod.map id project <$> (simulateQ implementation work).run left =
      Prod.map id project <$> (simulateQ implementation work).run right :=
  projected_program_map_congr implementation project one id work work rfl left right same

/-- The complete native upper program depends on its entering ledger only through the actual transcript-only view. -/
theorem native_program_view {Reader Response A : Type}
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (work : OracleComp RegistrationNativeInterface.FullSpec A)
    (left right : RegistrationNativeLedger.State) (same : nativeLedgerView left = nativeLedgerView right) :
    Prod.map id nativeLedgerView <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith draw crypto codec serverKid bounds) work).run left =
      Prod.map id nativeLedgerView <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.handlerWith draw crypto codec serverKid bounds) work).run right :=
  projected_program_congr _ nativeLedgerView (native_ledger_view draw crypto codec serverKid bounds) work left right same

/-- The actual public mode adapter and low compiler retain both transcript views on the same complete source program. -/
theorem original_handler_view {Reader Response : Type}
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).Domain)
    (left right : RegistrationNativeLedger.State) (same : nativeLedgerView left = nativeLedgerView right) :
    Prod.map id nativeLedgerView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith draw crypto codec serverKid bounds mode query).run left =
      Prod.map id nativeLedgerView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith draw crypto codec serverKid bounds mode query).run right := by
  have law := native_program_view draw crypto codec serverKid bounds
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper mode query) left right same
  have lowered := congrArg (fun work => simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower work) law
  simp only [simulateQ_map] at lowered
  unfold RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith
  rw [QueryImpl.apply_compose,
    ← QueryImpl.simulateQ_mapStateTBase_run, ← QueryImpl.simulateQ_mapStateTBase_run]
  exact lowered

/-- The complete client retains its nontranscript fields and its actual full test state in this transcript-only view. -/
def transcriptClientView (before : StateG CellService.Handle source KemSK) :=
  (nativeLedgerView before.ledger, before.roots, before.snapshots, before.history, before.flag)

/-- Transcript-only equality implies equality of the final bit-erasing client projection. -/
theorem transcript_client_erased (left right : StateG CellService.Handle source KemSK)
    (same : transcriptClientView left = transcriptClientView right) : clientView left = clientView right := by
  have fields := same
  simp only [transcriptClientView, Prod.mk.injEq] at fields
  obtain ⟨ledger, roots, snapshots, history, flag⟩ := fields
  obtain ⟨⟨legacy, test, fresh⟩, native⟩ := (nativeLedgerView_eq left.ledger right.ledger).mp ledger
  change left.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P) =
    right.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P) at legacy
  simp only [clientView, flag, test, native, legacy, fresh, roots, snapshots, history]

/-- The literal after-low update uses no hidden old transcript field. -/
theorem after_low_transcript_view {ObsT : Type}
    (lastOf : ObsT → Option CellService.Handle)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (observations : ObsT)
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle)
    (left right : StateG CellService.Handle source KemSK)
    (same : transcriptClientView left = transcriptClientView right) :
    transcriptClientView (afterLowG lastOf scope query reply observations view left) =
      transcriptClientView (afterLowG lastOf scope query reply observations view right) := by
  have fields := same
  simp only [transcriptClientView, Prod.mk.injEq] at fields
  obtain ⟨ledger, roots, snapshots, history, flag⟩ := fields
  simp only [transcriptClientView, afterLowG, roots, snapshots, history, flag, ledger]

/-- The physical lower state remains literal while only both client transcripts are viewed. -/
def transcriptStateProjection {T : Type} (before : StateG CellService.Handle source KemSK × T) :=
  (transcriptClientView before.1, before.2)

/-- Each complete actual view/low callback depends on the entering client transcripts only through their views. -/
theorem low_transcript_view {ObsT T : Type}
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (lastOf : ObsT → Option CellService.Handle)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (left right : StateG CellService.Handle source KemSK × T)
    (same : transcriptStateProjection left = transcriptStateProjection right) :
    Prod.map id transcriptStateProjection <$>
        (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack (lowG lastOf scope) implementation query).run left =
      Prod.map id transcriptStateProjection <$>
        (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack (lowG lastOf scope) implementation query).run right := by
  rcases left with ⟨clientLeft, lowerLeft⟩
  rcases right with ⟨clientRight, lowerRight⟩
  change (transcriptClientView clientLeft, lowerLeft) = (transcriptClientView clientRight, lowerRight) at same
  obtain ⟨clients, lower⟩ := Prod.mk.inj same
  subst lowerRight
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run,
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run]
  simp only [map_bind, map_pure]
  congr 1
  funext seen
  congr 1
  funext answer
  congr 1
  exact Prod.ext rfl (Prod.ext (after_low_transcript_view lastOf scope query answer.1.1 answer.1.2 seen.1
    clientLeft clientRight clients) rfl)

/-- The returned native view has a fixed carrier. -/
abbrev NativeLedgerViewType := RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ViewType nativeLedgerView

/-- The transcript-only client view has a fixed carrier for every source and provider type. -/
abbrev TranscriptClientViewType (source : RegistrationNativeMldsa.Source) (KemSK : Type) :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ViewType (transcriptClientView (source := source) (KemSK := KemSK))

/-- The complete original public client callback depends on both old transcripts only through their mode-P views, jointly with its actual lower state. -/
theorem ledger_view {ObsT T : Type}
    (implementation : QueryImpl (VSpec CellService.Handle ObsT source KemSK) (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (lastOf : ObsT → Option CellService.Handle)
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (left right : StateG CellService.Handle source KemSK × T)
    (same : transcriptStateProjection left = transcriptStateProjection right) :
    Prod.map id transcriptStateProjection <$>
        (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
          (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith draw lastOf crypto serverKid bounds)
          implementation query).run left =
      Prod.map id transcriptStateProjection <$>
        (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
          (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith draw lastOf crypto serverKid bounds)
          implementation query).run right := by
  let codec := RegistrationNativeWire.ledgerCodec
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
  have clients : transcriptClientView left.1 = transcriptClientView right.1 := congrArg Prod.fst same
  have ledgers : nativeLedgerView left.1.ledger = nativeLedgerView right.1.ledger := congrArg Prod.fst clients
  have scopes := scope_view query left.1 right.1 (transcript_client_erased left.1 right.1 clients)
  let workLeft := (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith
    draw crypto codec serverKid bounds .P query).run left.1.ledger
  let workRight := (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith
    draw crypto codec serverKid bounds .P query).run right.1.ledger
  have lifted := projected_program_map_congr
    (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack (lowG lastOf (scopeG query left.1)) implementation)
    transcriptStateProjection (low_transcript_view implementation lastOf (scopeG query left.1))
    (Prod.map id nativeLedgerView) workLeft workRight
    (original_handler_view draw crypto codec serverKid bounds .P query left.1.ledger right.1.ledger ledgers)
    left right same
  let finish (result : (((RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × NativeLedgerViewType) ×
      (TranscriptClientViewType source KemSK × T))) :=
    (result.1.1, ((result.1.2, result.2.1.2), result.2.2))
  have mapped := congrArg (fun work => finish <$> work) lifted
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run, ← scopes]
  simpa only [finish, workLeft, workRight, codec, Functor.map_map, Prod.map_def, Function.comp_apply, id_eq,
    transcriptStateProjection, transcriptClientView] using mapped

section Phase
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (CoreState first trigger recordFlat innerFlat)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady (FlatState)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger (drawConst)
variable {E J : Type} {base : OracleSpec J} [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World) (stop : Direction → Nat)
variable (direction : Direction) (position : Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)

/-- The generic actual record family is the original handler with the original real constant-bit coin. -/
noncomputable def recordFamily (bit : Bool) :=
  recordFlat cfg rootIndex target world stop direction position (drawConst bit) serverKid bounds

/-- Away from the first admitted test, both supplied bits execute the same complete original query. -/
theorem step_quiet (query : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Domain)
    (before : FlatState n source P KemSK) (quiet : (first before.1 && trigger query before.1) = false) :
    (recordFamily cfg rootIndex target world stop direction position serverKid bounds false query).run before =
      (recordFamily cfg rootIndex target world stop direction position serverKid bounds true query).run before := by
  cases entering : first before.1 with
  | false =>
      exact (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_after cfg rootIndex target world stop
        direction position serverKid bounds query before entering false).1.symm.trans
          (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_after cfg rootIndex target world stop
            direction position serverKid bounds query before entering true).1
  | true =>
      have silent : trigger query before.1 = false := by simpa only [entering, Bool.true_and] using quiet
      exact (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_quiet cfg rootIndex target world stop
        direction position serverKid bounds query before entering silent false).1.trans
          (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_quiet cfg rootIndex target world stop
            direction position serverKid bounds query before entering silent true).1.symm

end Phase
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.nativeLedgerView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.nativeLedgerView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.nativeLedgerView_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.nativeLedgerView_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_record_view' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_record_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_forward_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_forward_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_forward_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_record_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.LedgerViewType' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.LedgerViewType

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_secrecy_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_secrecy_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_secrecy_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_ledger_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_ledger_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_ledger_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_ledger_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_forward_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_secrecy_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.projected_program_map_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.projected_program_map_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.projected_program_map_congr includes [
  OracleComp.map_run_simulateQ_eq_of_query_map_eq]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.projected_program_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.projected_program_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.projected_program_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.projected_program_map_congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_program_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_program_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.projected_program_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_ledger_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.original_handler_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.original_handler_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.original_handler_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.native_program_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcriptClientView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcriptClientView

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcriptClientView includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.nativeLedgerView]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcript_client_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcript_client_erased

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcript_client_erased includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.nativeLedgerView_eq]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.after_low_transcript_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.after_low_transcript_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcriptStateProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcriptStateProjection

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcriptStateProjection includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.transcriptClientView]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.low_transcript_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.low_transcript_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.low_transcript_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.after_low_transcript_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.NativeLedgerViewType' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.NativeLedgerViewType

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.TranscriptClientViewType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.TranscriptClientViewType

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.projected_program_map_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.original_handler_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.low_transcript_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.recordFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.recordFamily

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.recordFamily includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.recordFlat,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.step_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.step_quiet

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.step_quiet includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_after,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_quiet]
