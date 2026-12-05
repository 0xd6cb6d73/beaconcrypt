-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsFoundations
/-! Both ledger transcripts are used through their original mode-P views. Actual Component reads and withholding preserve that view, including every policy and owner-lookup outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VQuery)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual public mode-P view preserves the chronological transcript length. -/
theorem sameView_length (left right : List PqxdhDeploymentInterface.Entry)
    (same : PqxdhDeploymentTranscript.SameView left right) : left.length = right.length := by
  simpa only [List.length_map] using congrArg List.length same

/-- Parsed-accept policy is a function of the mode-P transcript, for every wire and ordinal. -/
theorem parsed_session_view (wire : RegistrationNativeWire.Wire)
    (left right : List PqxdhDeploymentInterface.Entry) (same : PqxdhDeploymentTranscript.SameView left right)
    (session ordinal : Nat) :
    RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession wire left session ordinal =
      RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession wire right session ordinal := by
  have accepts : PqxdhDeploymentTranscript.acceptOf left = PqxdhDeploymentTranscript.acceptOf right :=
    funext fun _ => PqxdhDeploymentTranscript.findSome_view _
      (PqxdhDeploymentTranscript.view_respects _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)) left right same
  simp only [RegistrationNativePlatformPublicAdapterLiveFsStopRule.parsedSession,
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_view wire session left right same, accepts]

/-- Actual Slot policy ignores transcript differences hidden by the public mode-P view. -/
theorem policy_view {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (left right : List PqxdhDeploymentInterface.Entry) (same : PqxdhDeploymentTranscript.SameView left right)
    (before : Native n source P) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) :
    policy target left before request = policy target right before request := by
  cases request <;> simp only [policy, parsed_session_view _ left right same]

/-- Actual disclosure callbacks use the transcript only in the already public policy gate. -/
theorem read_after_policy_view {budget : PqxdhDeploymentInterface.Budget}
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (target : Session budget)
    (left right : List PqxdhDeploymentInterface.Entry) (same : PqxdhDeploymentTranscript.SameView left right)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : Native n source P) :
    readAfterPolicy (KemSK := KemSK) created credential target left request before =
      readAfterPolicy created credential target right request before := by
  unfold readAfterPolicy
  rw [policy_view target left right same before request]

/-- The stateful read keeps its complete masked reached state under the same transcript view. -/
theorem read_query_view {budget : PqxdhDeploymentInterface.Budget}
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (target : Session budget)
    (left right : List PqxdhDeploymentInterface.Entry) (same : PqxdhDeploymentTranscript.SameView left right)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) :
    readQuery (n := n) (P := P) (KemSK := KemSK) created credential target left request =
      readQuery created credential target right request := by
  funext before
  simp only [readQuery, read_after_policy_view created credential target left right same]

/-- Component Word reads are equal as complete computations for every pair of mode-P-equivalent transcripts. -/
theorem read_view {budget : PqxdhDeploymentInterface.Budget}
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (target : Session budget)
    (left right : List PqxdhDeploymentInterface.Entry) (same : PqxdhDeploymentTranscript.SameView left right)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) :
    Component.readWord (n := n) (P := P) (KemSK := KemSK) created credential target left request =
      Component.readWord created credential target right request := by
  simp only [Component.readWord, read_query_view created credential target left right same]

/-- Withholding a hidden skipped-key read does not inspect the transcript at all. -/
theorem withheld_view {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (left right : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : Native n source P) :
    withheld target left request before = withheld target right request before := by
  cases request <;> first | rfl | simp only [withheld, _root_.ite_self]

/-- The actual dispatcher sends mode-P-equivalent read transcripts to equal Component computations. -/
theorem word_read_view {E J : Type} {base : OracleSpec J} [primitive : AdapterSealPrimitive.Operations]
    {budget : PqxdhDeploymentInterface.Budget}
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : Session budget)
    (left right : List PqxdhDeploymentInterface.Entry) (same : PqxdhDeploymentTranscript.SameView left right)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) :
    Component.wordQueries cfg rootIndex target (.read left request) =
      Component.wordQueries cfg rootIndex target (.read right request) :=
  read_view cfg.created cfg.credential target left right same request

/-- The exact withholding marker agrees even when the supplied transcripts have no relation. -/
theorem word_withheld_view {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (left right : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : State n source P KemSK) :
    Component.queryWithheld target (.read left request) before =
      Component.queryWithheld target (.read right request) before :=
  withheld_view target left right request (maskNative before.1.1)

/-- Transcript erasure is compatible with every actual lower interpreter and retains the complete reached Word and lower state. -/
theorem interpreted_read_view {E J T : Type} {base : OracleSpec J} [primitive : AdapterSealPrimitive.Operations]
    {budget : PqxdhDeploymentInterface.Budget}
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : Session budget) (world : CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat)
    (implementation : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT T ProbComp))
    (left right : List PqxdhDeploymentInterface.Entry) (same : PqxdhDeploymentTranscript.SameView left right)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : State n source P KemSK × (Nat × T)) :
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.wordWith cfg rootIndex target world stop direction position
      implementation (.read left request)).run before =
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.wordWith cfg rootIndex target world stop direction position
        implementation (.read right request)).run before := by
  rcases before with ⟨word, next, lower⟩
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.wordWith,
    RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply,
    word_read_view cfg rootIndex target left right same request]
  rfl

/-- The actual test scope reads only the kept history and native transcript length. -/
theorem scope_view (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain)
    (left right : StateG CellService.Handle source KemSK) (same : clientView left = clientView right) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG query left =
      RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG query right := by
  obtain ⟨_, _, native, _, _, _, _, history⟩ := client_fields left right same
  have length : left.ledger.transcript.length = right.ledger.transcript.length := by
    simpa only [List.length_map] using congrArg List.length native
  cases query with
  | inl core => rfl
  | inr secrecy =>
      cases secrecy <;> simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG, length, history]

/-- The transcript-only legacy view retains the actual test state and fresh messages. -/
def ledgerStateView (before : PqxdhDeploymentSecrecy.Ledger) :=
  (before.transcript.map (PqxdhDeploymentInterface.Entry.view .P), before.test, before.fresh)

/-- The existing relation is exactly equality of the transcript-only view. -/
theorem ledgerStateView_eq (left right : PqxdhDeploymentSecrecy.Ledger) :
    ledgerStateView left = ledgerStateView right ↔ PqxdhRecordLiftHiding.LedgerRel left right := by
  simp only [ledgerStateView, Prod.mk.injEq, PqxdhRecordLiftHiding.LedgerRel, PqxdhDeploymentTranscript.SameView]

/-- Appending the same actual reply preserves the transcript quotient and every other ledger field. -/
theorem ledger_record_view (left right : PqxdhDeploymentSecrecy.Ledger)
    (same : ledgerStateView left = ledgerStateView right)
    (query : PqxdhDeploymentInterface.Query) (reply : PqxdhDeploymentInterface.FullSpec.Range query) :
    ledgerStateView (left.record query reply) = ledgerStateView (right.record query reply) :=
  (ledgerStateView_eq _ _).mpr (PqxdhRecordLiftHiding.ledgerRel_record left right
    ((ledgerStateView_eq left right).mp same) query reply reply rfl)

/-- An ordinary original ledger callback depends on its entering transcript only through its public view. -/
theorem ledger_forward_view {Reader Response : Type}
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : PqxdhDeploymentInterface.Spec.Domain)
    (left right : PqxdhDeploymentSecrecy.Ledger) (same : ledgerStateView left = ledgerStateView right) :
    Prod.map id ledgerStateView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith draw crypto codec serverKid bounds (.inl query)).run left =
      Prod.map id ledgerStateView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith draw crypto codec serverKid bounds (.inl query)).run right := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith,
    StateT.run, Functor.map_map]
  congr 1
  funext reply
  exact congrArg (Prod.mk reply) (ledger_record_view left right same (.inl query) reply)

/-- Replacing the returned test session after the same record operation preserves the transcript quotient. -/
theorem ledger_test_record_view (left right : PqxdhDeploymentSecrecy.Ledger)
    (same : ledgerStateView left = ledgerStateView right)
    (query : PqxdhDeploymentInterface.Query) (reply : PqxdhDeploymentInterface.FullSpec.Range query)
    (test : Option PqxdhDeploymentSecrecy.TestState) :
    ledgerStateView {left.record query reply with test := test} =
      ledgerStateView {right.record query reply with test := test} :=
  congrArg (fun value => (value.1, test, value.2.2)) (ledger_record_view left right same query reply)

/-- The actual test callback reads the old transcript only through its public session designation. -/
theorem ledger_test_view {Reader Response : Type}
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (handle : PqxdhDeploymentInterface.Handle)
    (testLeft testRight : Pqxdh.Bytes) (left right : PqxdhDeploymentSecrecy.Ledger)
    (same : ledgerStateView left = ledgerStateView right) :
    Prod.map id ledgerStateView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith draw crypto codec serverKid bounds
          (.inr (.test handle testLeft testRight))).run left =
      Prod.map id ledgerStateView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith draw crypto codec serverKid bounds
          (.inr (.test handle testLeft testRight))).run right := by
  obtain ⟨transcripts, tests, _⟩ := (ledgerStateView_eq left right).mp same
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith, StateT.run]
  by_cases allowed : PqxdhDeploymentSecrecy.Admissible testLeft testRight
  · simp only [allowed, ↓reduceIte]
    rw [tests]
    cases phase : right.test with
    | none =>
        simp only [map_bind, bind_pure_comp, Functor.map_map]
        congr 1
        funext bit
        congr 1
        funext reply
        exact congrArg (Prod.mk reply) (ledger_test_record_view left right same
          (.inr (.test handle testLeft testRight)) reply (some ⟨bit, handle, 1⟩))
    | some session =>
        dsimp only
        have sessionView := PqxdhRecordLiftHiding.sameSession_view crypto codec serverKid left.transcript right.transcript
          transcripts session.first handle
        by_cases paired : PqxdhDeploymentSecrecy.SameSession crypto codec serverKid right.transcript session.first handle
        · have pairedLeft := sessionView.mpr paired
          simp only [pairedLeft, paired, ↓reduceIte, bind_pure_comp, Functor.map_map]
          congr 1
          funext reply
          exact congrArg (Prod.mk reply) (ledger_test_record_view left right same
            (.inr (.test handle testLeft testRight)) reply (some {session with count := session.count + 1}))
        · have pairedLeft : ¬ PqxdhDeploymentSecrecy.SameSession crypto codec serverKid left.transcript session.first handle :=
            fun held => paired (sessionView.mp held)
          simp only [pairedLeft, paired, ↓reduceIte, map_pure]
          congr 1
          exact congrArg (Prod.mk none) (ledger_record_view left right same (.inr (.test handle testLeft testRight)) none)
  · simp only [allowed, ↓reduceIte, map_pure]
    congr 1
    exact congrArg (Prod.mk none) (ledger_record_view left right same (.inr (.test handle testLeft testRight)) none)

/-- Replacing the returned fresh list after the same record operation preserves the transcript quotient. -/
theorem ledger_fresh_record_view (left right : PqxdhDeploymentSecrecy.Ledger)
    (same : ledgerStateView left = ledgerStateView right)
    (query : PqxdhDeploymentInterface.Query) (reply : PqxdhDeploymentInterface.FullSpec.Range query)
    (fresh : List PqxdhDeploymentSecrecy.FreshEntry) :
    ledgerStateView {left.record query reply with fresh := fresh} =
      ledgerStateView {right.record query reply with fresh := fresh} :=
  congrArg (fun value => (value.1, value.2.1, fresh)) (ledger_record_view left right same query reply)

/-- Fresh messages are sampled by the same law, retained verbatim and then sent under the same transcript quotient. -/
theorem ledger_fresh_view {Reader Response : Type}
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (handle : PqxdhDeploymentInterface.Handle) (length : Nat)
    (left right : PqxdhDeploymentSecrecy.Ledger) (same : ledgerStateView left = ledgerStateView right) :
    Prod.map id ledgerStateView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith draw crypto codec serverKid bounds
          (.inr (.fresh handle length))).run left =
      Prod.map id ledgerStateView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith draw crypto codec serverKid bounds
          (.inr (.fresh handle length))).run right := by
  have fresh := ((ledgerStateView_eq left right).mp same).2.2
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith, StateT.run]
  by_cases bounded : bounds.min ≤ length ∧ length ≤ bounds.max
  · simp only [bounded, _root_.true_and, ↓reduceIte, map_bind, bind_pure_comp, Functor.map_map]
    congr 1
    funext message
    congr 1
    funext reply
    rw [← fresh]
    exact congrArg (Prod.mk reply) (ledger_fresh_record_view left right same
      (.inr (.fresh handle length)) reply (left.fresh ++ [⟨handle, message, reply⟩]))
  · simp only [bounded, ↓reduceIte, map_pure]
    congr 1
    exact congrArg (Prod.mk none) (ledger_record_view left right same (.inr (.fresh handle length)) none)

/-- Every original fixed-draw ledger callback factors its entering transcript through the mode-P view. -/
theorem legacy_ledger_view {Reader Response : Type}
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : PqxdhDeploymentInterface.FullSpec.Domain)
    (left right : PqxdhDeploymentSecrecy.Ledger) (same : ledgerStateView left = ledgerStateView right) :
    Prod.map id ledgerStateView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith draw crypto codec serverKid bounds query).run left =
      Prod.map id ledgerStateView <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerImplWith draw crypto codec serverKid bounds query).run right := by
  cases query with
  | inl core => exact ledger_forward_view draw crypto codec serverKid bounds core left right same
  | inr secrecy =>
      cases secrecy with
      | test handle testLeft testRight => exact ledger_test_view draw crypto codec serverKid bounds handle testLeft testRight left right same
      | fresh handle length => exact ledger_fresh_view draw crypto codec serverKid bounds handle length left right same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.sameView_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.sameView_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.parsed_session_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.parsed_session_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.parsed_session_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_view,
  BeaconcryptCore.Computational.PqxdhDeploymentTranscript.findSome_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.policy_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.policy_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.policy_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.parsed_session_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_after_policy_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_after_policy_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_after_policy_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.policy_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_query_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_query_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_after_policy_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_query_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.withheld_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.withheld_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_read_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_read_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_read_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_withheld_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_withheld_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_withheld_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.withheld_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.interpreted_read_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.interpreted_read_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.interpreted_read_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.word_read_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.scope_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.scope_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.scope_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_fields]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledgerStateView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledgerStateView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledgerStateView_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledgerStateView_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_record_view' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_record_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_record_view includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftHiding.ledgerRel_record]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_forward_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_forward_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_forward_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_record_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_test_record_view' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_test_record_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_test_record_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_record_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_test_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_test_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_test_view includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftHiding.sameSession_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_test_record_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_fresh_record_view' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_fresh_record_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_fresh_record_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_record_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_fresh_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_fresh_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_fresh_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_fresh_record_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_ledger_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_ledger_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.legacy_ledger_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_forward_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_test_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.ledger_fresh_view]
