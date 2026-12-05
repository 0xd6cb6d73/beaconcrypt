-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverReceiptLive
/-! Initial captured tags remain in the same actual root-query log. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open PqxdhCorrelatedExpand (RootSpec)
open PqxdhCorrelatedExtractFamily (Message)

/-- The actual root logger only extends its incoming log, for arbitrary adaptive work. -/
theorem root_log_prefix {Value : Type} (work : OracleComp RootSpec Value) (past : List Message)
    (actual : Value × List Message)
    (called : actual ∈ support ((simulateQ
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.handler work).run past)) :
    List.IsPrefix past actual.2 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.handler (fun reached => List.IsPrefix past reached)
    (by
      intro query before prior reached supported
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.handler, StateT.run,
        ← map_eq_pure_bind] at supported
      obtain ⟨answer, _, rfl⟩ := mem_support_map_peel _ _ supported
      cases query with
      | inl primitive => exact prior
      | inr label => exact prior.trans ⟨[label], rfl⟩)
    work past ⟨[], by simp⟩ actual called

open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT ObsT)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState Logged)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (labels)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
variable (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
local notation "W" => RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT setup checks ambient
  selected pairs publicKey challenge selectedAccept created credential policy
local notation "TS" => TagState (n := n) (source := source) (P := P) (KemSK := KemSK)

/-- Every actual Word callback preserves the old literal root-label prefix. -/
theorem word_label_prefix (query : (VSpec RootT ObsT source KemSK).Domain)
    (before : TS) (actual : (VSpec RootT ObsT source KemSK).Range query × TS)
    (called : actual ∈ support ((W query).run before)) :
    List.IsPrefix (labels before.1.2.2) (labels actual.2.1.2.2) := by
  have mapped : (actual, labels actual.2.1.2.2) ∈ support
      ((fun result => (result, labels result.2.1.2.2)) <$> (W query).run before) := by
    rw [support_map]
    exact ⟨actual, called, rfl⟩
  rw [← RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.word_tracks setup checks ambient
    selected pairs publicKey challenge selectedAccept created credential policy query before] at mapped
  exact root_log_prefix ((W query).run before) (labels before.1.2.2) _ mapped

private theorem word_query_logged (query : (VSpec RootT ObsT source KemSK).Domain)
    (before : TS) (actual : (VSpec RootT ObsT source KemSK).Range query × TS)
    (prior : Logged before) (called : actual ∈ support ((W query).run before)) : Logged actual.2 := by
  cases query with
  | view =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT, StateT.run] at called
    obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
    exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_logged setup checks ambient
      selected pairs publicKey challenge selectedAccept _ before prior point supported
  | low parsed query =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT, StateT.run] at called
    obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
    exact (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tag_logged setup checks ambient
      selected pairs publicKey challenge selectedAccept _ before prior point supported).2
  | read transcript request =>
    exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_logged setup checks ambient
      selected pairs publicKey challenge selectedAccept _ before prior actual called
  | kem handle =>
    exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_logged setup checks ambient
      selected pairs publicKey challenge selectedAccept _ before prior actual called

/-- A tag in the SAME actual view is a label of that callback's actual reached Word trace. -/
theorem word_view_tag_logged (before : TS)
    (actual : View RootT × TS) (prior : Logged before)
    (called : actual ∈ support ((W .view).run before)) :
    ∀ handle root, actual.1.tokens handle = some root → ∀ message, root.2 = some message →
      message ∈ labels actual.2.1.2.2 := by
  have logged := word_query_logged setup checks ambient selected pairs publicKey challenge selectedAccept
    created credential policy .view before actual prior called
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT, StateT.run] at called
  obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
  intro handle root found message tagged
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tagView,
    Option.map_eq_some_iff] at found
  obtain ⟨native, present, same⟩ := found
  exact logged handle message ((congrArg Prod.snd same).trans tagged)

private theorem word_program_facts {Value : Type} (work : OracleComp (VSpec RootT ObsT source KemSK) Value)
    (before : TS) (actual : Value × TS) (prior : Logged before)
    (called : actual ∈ support ((simulateQ W work).run before)) :
    Logged actual.2 ∧ List.IsPrefix (labels before.1.2.2) (labels actual.2.1.2.2) := by
  constructor
  · exact OracleComp.simulateQ_run_preserves_inv_of_query W Logged
      (by
        intro query current invariant reached supported
        exact word_query_logged setup checks ambient selected pairs publicKey challenge selectedAccept
          created credential policy query current reached invariant supported)
      work before prior actual called
  · exact OracleComp.simulateQ_run_preserves_inv_of_query W
      (fun current => List.IsPrefix (labels before.1.2.2) (labels current.1.2.2))
      (by
        intro query current invariant reached supported
        exact invariant.trans (word_label_prefix setup checks ambient selected pairs publicKey challenge selectedAccept
          created credential policy query current reached supported))
      work before ⟨[], by simp⟩ actual called

open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
local notation "GI" => StateGI RootT source KemSK
local notation "InitSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)
local notation "initial" => initialG RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastOf
private def initial_log_inv (before : GI × TS) : Prop :=
  Logged before.2 ∧ ∀ held, before.1.selected = some held → ∀ root,
    held.view.tokens held.session = some root → ∀ message, root.2 = some message →
      message ∈ labels before.2.1.2.2

private theorem state_map_apply {σ A B : Type} (f : A → B)
    (work : StateT σ (OracleComp RootSpec) A) (before : σ) :
    (f <$> work) before = (fun point => (f point.1, point.2)) <$> work before :=
  StateT.run_map f work before

private theorem state_bind_apply {σ A B : Type} (work : StateT σ (OracleComp RootSpec) A)
    (next : A → StateT σ (OracleComp RootSpec) B) (before : σ) :
    (work >>= next) before = (work before >>= fun point => next point.1 point.2) := rfl

private theorem state_pure_apply {σ A : Type} (value : A) (before : σ) :
    (pure value : StateT σ (OracleComp RootSpec) A) before = pure (value, before) := rfl

attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT

private theorem initial_query_log_inv (refused : Option Nat) (bit : Bool) (query : (InitSpec).Domain)
    (before : GI × TS) (actual : ((InitSpec).Range query × GI) × TS)
    (prior : initial_log_inv before)
    (called : actual ∈ support ((simulateQ W ((initial refused bit query).run before.1)).run before.2)) :
    initial_log_inv (actual.1.2, actual.2) := by
  have facts := word_program_facts setup checks ambient selected pairs publicKey challenge selectedAccept
    created credential policy ((initial refused bit query).run before.1) before.2 actual prior.1 called
  refine ⟨facts.1, ?_⟩
  cases query with
  | inl issued =>
    cases issued with
    | inl ordinary =>
      simp only [initialG, StateT.run, bind_pure_comp, simulateQ_map, state_map_apply] at called
      obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
      intro held chosen root found message tagged
      exact facts.2.subset (prior.2 held chosen root found message tagged)
    | inr challengeQuery =>
      cases challengeQuery with
      | build session left right =>
        by_cases admitted : !before.1.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
        · simp only [initialG, ite_eq_left admitted, lowViewG, StateT.run, simulateQ_bind, simulateQ_pure,
            simulateQ_spec_query, state_bind_apply, state_pure_apply, bind_assoc] at called
          obtain ⟨viewed, viewSupport, rest⟩ := mem_support_bind_peel _ _ called
          obtain ⟨completed, buildSupport, terminal⟩ := mem_support_bind_peel _ _ rest
          rcases terminal with rfl
          intro held chosen root found message tagged
          have same := Option.some.inj chosen
          subst held
          have member := word_view_tag_logged setup checks ambient selected pairs publicKey challenge selectedAccept
            created credential policy before.2 viewed prior.1 viewSupport session root found message tagged
          exact (word_label_prefix setup checks ambient selected pairs publicKey challenge selectedAccept
            created credential policy _ viewed.2 completed buildSupport).subset member
        · simp only [initialG, ite_eq_right admitted, StateT.run, simulateQ_pure, state_pure_apply,
            support_pure, Set.mem_singleton_iff] at called
          rcases called with rfl
          exact prior.2
  | inr request =>
    simp only [initialG, StateT.run, bind_pure_comp, simulateQ_map, state_map_apply] at called
    obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
    intro held chosen root found message tagged
    exact facts.2.subset (prior.2 held chosen root found message tagged)

private theorem initial_program_log_inv (refused : Option Nat) (bit : Bool) {Value : Type}
    (work : OracleComp InitSpec Value) (before : GI × TS) (actual : (Value × GI) × TS)
    (prior : initial_log_inv before)
    (called : actual ∈ support ((simulateQ W ((simulateQ (initial refused bit) work).run before.1)).run before.2)) :
    initial_log_inv (actual.1.2, actual.2) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run] at called
  obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack (initial refused bit) W) initial_log_inv
    (by
      intro query current invariant reached called
      rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply] at called
      obtain ⟨actual, supported, rfl⟩ := mem_support_map_peel _ _ called
      exact initial_query_log_inv setup checks ambient selected pairs publicKey challenge selectedAccept
        created credential policy refused bit query current actual invariant supported)
    work before prior point supported

/-- The SAME original initial adaptive program preserves captured-dispatch tag membership. -/
theorem initial_program_tags_logged (refused : Option Nat) (bit : Bool) {Value : Type}
    (work : OracleComp InitSpec Value) (before : GI × TS) (actual : (Value × GI) × TS)
    (prior : Logged before.2 ∧ ∀ held, before.1.selected = some held → ∀ root,
      held.view.tokens held.session = some root → ∀ message, root.2 = some message →
        message ∈ labels before.2.1.2.2)
    (called : actual ∈ support ((simulateQ W ((simulateQ (initial refused bit) work).run before.1)).run before.2)) :
    Logged actual.2 ∧ ∀ held, actual.1.2.selected = some held → ∀ root,
      held.view.tokens held.session = some root → ∀ message, root.2 = some message →
        message ∈ labels actual.2.1.2.2 := by
  exact initial_program_log_inv setup checks ambient selected pairs publicKey challenge selectedAccept
    created credential policy refused bit work before actual prior called

/-- Actual empty initial metadata and the cold tag table internally supply dispatch-tag validity. -/
theorem initial_cold_dispatch_logged (refused : Option Nat) (bit : Bool) {Value : Type}
    (work : OracleComp InitSpec Value) (native : Native (n := n) (source := source) (P := P))
    (actual : (Value × GI) × TS)
    (called : actual ∈ support ((simulateQ W ((simulateQ (initial refused bit) work).run initialClientGI)).run
      (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none))) :
    ∀ message, RegistrationNativePlatformPublicAdapterLiveFsInitialTag.dispatchTag actual.1.2 = some message →
      message ∈ labels actual.2.1.2.2 := by
  have prior : initial_log_inv (KemSK := KemSK) (initialClientGI,
      (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none)) := by
    constructor
    · intro handle message impossible
      nomatch impossible
    · intro held impossible
      nomatch impossible
  have facts := initial_program_log_inv setup checks ambient selected pairs publicKey challenge selectedAccept
    created credential policy refused bit work _ actual prior called
  intro message tagged
  simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialTag.dispatchTag, capturedRoot,
    Option.bind_eq_some_iff] at tagged
  obtain ⟨root, ⟨held, chosen, found⟩, coordinate⟩ := tagged
  exact facts.2 held chosen root found message coordinate

/-- The extra root log and Word labels agree at the SAME complete supported result. -/
theorem word_logged_trace {Value : Type} (work : OracleComp (VSpec RootT ObsT source KemSK) Value)
    (before : TS) (actual : (Value × TS) × List Message)
    (called : actual ∈ support ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.handler
      ((simulateQ W work).run before)).run (labels before.1.2.2))) :
    actual.2 = labels actual.1.2.1.2.2 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run] at called
  obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack W
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.handler)
    (fun current => current.2 = labels current.1.1.2.2)
    (by
      intro query current invariant reached called
      rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply] at called
      obtain ⟨actual, supported, rfl⟩ := mem_support_map_peel _ _ called
      rw [invariant, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.word_tracks setup checks ambient
        selected pairs publicKey challenge selectedAccept created credential policy query current.1] at supported
      obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ supported
      rfl)
    work (before, labels before.1.2.2) rfl point supported

/-- The actual cold initial dispatch tag belongs to the SAME complete actual root-logged result. -/
theorem initial_cold_root_logged (refused : Option Nat) (bit : Bool) {Value : Type}
    (work : OracleComp InitSpec Value) (native : Native (n := n) (source := source) (P := P))
    (actual : ((Value × GI) × TS) × List Message)
    (called : actual ∈ support ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.handler
      ((simulateQ W ((simulateQ (initial refused bit) work).run initialClientGI)).run
        (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none))).run [])) :
    ∀ message, RegistrationNativePlatformPublicAdapterLiveFsInitialTag.dispatchTag actual.1.1.2 = some message →
      message ∈ actual.2 := by
  have trace := word_logged_trace setup checks ambient selected pairs publicKey challenge selectedAccept
    created credential policy ((simulateQ (initial refused bit) work).run initialClientGI)
    (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none) actual called
  have projected : actual.1 ∈ support ((simulateQ W ((simulateQ (initial refused bit) work).run initialClientGI)).run
      (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none)) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_forget
      ((simulateQ W ((simulateQ (initial refused bit) work).run initialClientGI)).run
        (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none)) []]
    rw [support_map]
    exact ⟨actual, called, rfl⟩
  intro message tagged
  rw [trace]
  exact initial_cold_dispatch_logged setup checks ambient selected pairs publicKey challenge selectedAccept
    created credential policy refused bit work native actual.1 projected message tagged


#guard_full_output_values root_log_prefix includes [OracleComp.simulateQ_run_preserves_inv_of_query]
#guard_full_output_values word_label_prefix includes [root_log_prefix, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.word_tracks]
#guard_full_output_values word_view_tag_logged includes [word_query_logged]
#guard_full_output_values initial_program_tags_logged includes [initial_program_log_inv, initial_query_log_inv]
#guard_full_output_values initial_cold_dispatch_logged includes [initial_program_log_inv]
#guard_full_output_values word_logged_trace includes [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.word_tracks]
#guard_full_output_values initial_cold_root_logged includes [word_logged_trace, initial_cold_dispatch_logged]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.root_log_prefix' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.root_log_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.word_label_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.word_label_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.word_view_tag_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.word_view_tag_logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_tags_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_tags_logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_cold_dispatch_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_cold_dispatch_logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.word_logged_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.word_logged_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_cold_root_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_cold_root_logged
