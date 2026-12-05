-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace
/-! Definitions of the tag-reporting wrapper over the uniform-root Word layer of the live indexed template and its structural laws. `wrapper` runs the original `LiveFsIndexedWord.expandService` callback unchanged, reports in callback order the reply bytes and family coordinate of every fixed-info WordRead that this callback appended to the private trace, and updates a ghost token-tag table at an Accept callback that returned a token handle with the coordinate of the last fixed WordRead of that callback. Forgetting reports and tags recovers every original callback and program (`erase`, `program_erase`), and the report is exactly the appended trace suffix (`report_appended`), so provenance is the trace position of an entry and never its bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord
open PqxdhKemIndCca
open PqxdhCorrelatedExtractFamily (Message)
open PqxdhCorrelatedExpand (RootSpec RootOracle)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec exposed liveWord)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (coordinate labels)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- One reported fixed root callback: its reply bytes and its family coordinate, if it is an admitted opaque request. -/
abbrev Report := List (core.option.Option (Array Std.U8 32#usize) × Option Message)

/-- The live indexed template interface whose every reply also carries the report of its own callback. -/
abbrev TagSpec : OracleSpec (Spec (n := n) (source := source) (KemSK := KemSK)).Domain :=
  fun query => (Spec (n := n) (source := source) (KemSK := KemSK)).Range query × Report

/-- The Word state with a ghost token-tag table. -/
abbrev TagState := WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × (Nat → Option Message)

/-- The entries appended after the first `before.length` positions, read by trace position. -/
def report {T : Type} (before after : List (WordRead T KemSK)) : Report :=
  (after.drop before.length).map fun entry => (entry.reply, coordinate entry)

/-- An Accept that returned a token handle tags it with the coordinate of the last fixed WordRead of its own callback. -/
def acceptTag (accepted : Option Nat) (reported : Report) (tags : Nat → Option Message) : Nat → Option Message :=
  match accepted with
  | some handle => Function.update tags handle (reported.getLast?.bind Prod.snd)
  | none => tags

/-- Only a successful Accept callback changes the token-tag table. -/
def tokenUpdate : (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain) →
    (Spec (n := n) (source := source) (KemSK := KemSK)).Range query → Report → (Nat → Option Message) → (Nat → Option Message)
  | .inl (.inl (_, .inl (.inr (.accept _)))), reply, reported, tags => acceptTag reply.1 reported tags
  | _, _, _, tags => tags

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (selectedAccept : Nat)

local notation "service" => RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected pairs publicKey challenge selectedAccept

/-- The tag-reporting Word wrapper: the original indexed Word callback, its own appended report, and the token-tag update. -/
noncomputable def wrapper : QueryImpl (TagSpec (n := n) (source := source) (KemSK := KemSK))
    (StateT (TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) (OracleComp RootSpec)) := fun query s =>
  (fun z => ((z.1, report s.1.2.2 z.2.2.2), (z.2, tokenUpdate query z.1 (report s.1.2.2 z.2.2.2) s.2))) <$>
    (service query).run s.1

/-- The wrapper is the original callback followed by a deterministic report and tag update. -/
theorem wrapper_run (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (wrapper setup checks ambient selected pairs publicKey challenge selectedAccept query).run s =
      (fun z => ((z.1, report s.1.2.2 z.2.2.2), (z.2, tokenUpdate query z.1 (report s.1.2.2 z.2.2.2) s.2))) <$>
        (service query).run s.1 := rfl

/-- Forgetting the report and the token tags recovers the original Word callback exactly. -/
theorem erase (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (fun z => (z.1.1, z.2.1)) <$> (wrapper setup checks ambient selected pairs publicKey challenge selectedAccept query).run s =
      (service query).run s.1 := by
  rw [wrapper_run, Functor.map_map]
  exact id_map _


/-- Forgetting reports turns an indexed template program into a program over the tag-reporting interface. -/
def forget : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (OracleComp (TagSpec (n := n) (source := source) (KemSK := KemSK))) :=
  fun query => Prod.fst <$> (TagSpec (n := n) (source := source) (KemSK := KemSK)).query query

/-- Forgetting reports and tags recovers every original adaptive template program with its full Word state. -/
theorem program_erase (work : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Value)
    (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id Prod.fst <$> (simulateQ (wrapper setup checks ambient selected pairs publicKey challenge selectedAccept)
      (simulateQ forget work)).run s = (simulateQ service work).run s.1 := by
  induction work using OracleComp.inductionOn generalizing s with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, forget, StateT.run_bind, map_bind, bind_map_left]
    rw [← erase setup checks ambient selected pairs publicKey challenge selectedAccept query s, bind_map_left]
    exact bind_congr fun z => ih z.1.1 z.2


open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace (program_prefix)

/-- Provenance by callback occurrence: the report is exactly the list of WordReads that this callback appended to the trace. -/
theorem report_appended (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (z) (hz : z ∈ support ((wrapper setup checks ambient selected pairs publicKey challenge selectedAccept query).run s)) :
    ∃ suffix, z.2.1.2.2 = s.1.2.2 ++ suffix ∧ z.1.2 = suffix.map fun entry => (entry.reply, coordinate entry) := by
  rw [wrapper_run, support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨suffix, appended⟩ := program_prefix setup ambient selected pairs publicKey challenge (exposed selectedAccept query)
    (liveWord setup checks query) s.1 x hx
  refine ⟨suffix, appended, ?_⟩
  simp only [report, appended, List.drop_left]

/-- Each supported wrapper step updates the token-tag table from its own reply and report. -/
theorem tag_step (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (z) (hz : z ∈ support ((wrapper setup checks ambient selected pairs publicKey challenge selectedAccept query).run s)) :
    z.2.2 = tokenUpdate query z.1.1 z.1.2 s.2 := by
  rw [wrapper_run, support_map] at hz
  obtain ⟨x, -, rfl⟩ := hz
  rfl

/-- A token tag either keeps its old value or becomes the last reported coordinate of the current callback. -/
theorem tokenUpdate_cases (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (reply : (Spec (n := n) (source := source) (KemSK := KemSK)).Range query) (reported : Report)
    (tags : Nat → Option Message) (handle : Nat) :
    tokenUpdate query reply reported tags handle = tags handle ∨
      tokenUpdate query reply reported tags handle = reported.getLast?.bind Prod.snd := by
  unfold tokenUpdate
  split
  · rename_i reply'
    cases (reply'.1 : Option Nat) with
    | none => exact Or.inl rfl
    | some accepted =>
      by_cases same : handle = accepted
      · right
        subst same
        exact Function.update_self _ _ _
      · left
        exact Function.update_of_ne same _ _
  · exact Or.inl rfl

#guard_full_output_values wrapper includes [RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService, report, tokenUpdate]
#guard_full_output_values program_erase includes [erase]
#guard_full_output_values report_appended includes [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWordTrace.program_prefix]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.Report' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.Report

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.TagSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.TagSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.TagState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.TagState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.acceptTag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.acceptTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tokenUpdate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tokenUpdate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.wrapper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.wrapper

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.wrapper_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.wrapper_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report_appended' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report_appended

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tag_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tag_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tokenUpdate_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tokenUpdate_cases
