-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Pending and retained Server descriptors refer to actual private root-read occurrences by exact original request and symbolic word. Pure receipt updates preserve this provenance through authentication and retention; no output equality identifies a root. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead WordBase wordTrace)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (Root Binding State Spec step Context)
open RegistrationNativePlatformPublicAdapterArchivalRootService (Fixed)
variable {n : Nat} {KemSK E T : Type} {source : RegistrationNativeMldsa.Source}

def HasRoot (past : List (WordRead T KemSK)) (root : Root) : Prop :=
  ∃ entry ∈ past, entry.original = root.original ∧ entry.word = root.word

def Covered (past : List (WordRead T KemSK)) (receipts : State) : Prop :=
  (∀ root, receipts.pending = some root → Fixed root.original → HasRoot past root) ∧
    ∀ binding ∈ receipts.retained, Fixed binding.root.original → HasRoot past binding.root

def advance (before : WordBase (T := T) (KemSK := KemSK))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) :
    (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query →
      List (WordRead T KemSK) → List (WordRead T KemSK) :=
  match query with
  | .inr (.inl (.inr selected)) => wordTrace before (.inr selected)
  | _ => fun _ past => past

/-- Successful actual retention consumes the covered pending descriptor and preserves every earlier binding. -/
theorem retain_covered (past : List (WordRead T KemSK)) (context : Context) (root : Root)
    (bindings : List Binding) (accepted : agreement.ServerAgreement) (handle : Nat)
    (covered : Covered past ⟨some context, some root, bindings⟩) :
    Covered past (step (n := n) (source := source) (E := E) (KemSK := KemSK)
      (.inl (.inr (.retain accepted))) (.ok (some handle)) ⟨some context, some root, bindings⟩) := by
  constructor
  · rintro requested ⟨⟩
  · intro binding present fixed
    rcases List.mem_append.mp present with prior | fresh
    · exact covered.2 binding prior fixed
    · rcases List.mem_singleton.mp fresh with rfl
      exact covered.1 root rfl fixed

/-- Appending later private reads preserves each earlier exact descriptor occurrence. -/
theorem hasRoot_append (past future : List (WordRead T KemSK)) (root : Root)
    (present : HasRoot past root) : HasRoot (past ++ future) root :=
  let ⟨entry, found, original, word⟩ := present
  ⟨entry, List.mem_append_left future found, original, word⟩

/-- Later root reads preserve every pending and retained exact descriptor witness. -/
theorem covered_append (past future : List (WordRead T KemSK)) (receipts : State)
    (covered : Covered past receipts) : Covered (past ++ future) receipts :=
  ⟨fun root pending fixed => hasRoot_append past future root (covered.1 root pending fixed),
    fun binding present fixed => hasRoot_append past future binding.root (covered.2 binding present fixed)⟩

/-- Authentication can clear unmatched pending context without removing any retained occurrence witness. -/
theorem clear_covered (past : List (WordRead T KemSK)) (receipts : State) (context : Option Context)
    (covered : Covered past receipts) : Covered past {receipts with context, pending := none} :=
  ⟨(fun _ impossible => nomatch impossible), covered.2⟩

/-- The same root callback appends its original descriptor and exact symbolic word, even when its reply is absent. -/
theorem root_covered (before : WordBase (T := T) (KemSK := KemSK))
    (original : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (reply : core.option.Option (Array Std.U8 32#usize)) (past : List (WordRead T KemSK))
    (receipts : State) (covered : Covered past receipts) :
    Covered (wordTrace before (.inr (original, word)) reply past)
      {receipts with pending := some ⟨original, word⟩} := by
  constructor
  · intro requested same fixed
    rcases Option.some.inj same with rfl
    exact ⟨⟨before, original, word, reply⟩, by simp [wordTrace, fixed], rfl, rfl⟩
  · intro binding present fixed
    by_cases nextFixed : Fixed original
    · simpa only [wordTrace, nextFixed, ite_true] using
        hasRoot_append past [⟨before, original, word, reply⟩] binding.root (covered.2 binding present fixed)
    · simpa only [wordTrace, nextFixed, ite_false] using covered.2 binding present fixed

/-- Private observation begins with no unsupported pending or retained descriptor, for any prior history. -/
theorem empty_covered (past : List (WordRead T KemSK)) : Covered past ⟨none, none, []⟩ := by
  simp [Covered]

/-- Every literal receipt update follows the same root-history append, including authentication failure and unsuccessful retention. -/
theorem step_covered (before : WordBase (T := T) (KemSK := KemSK))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (past : List (WordRead T KemSK)) (receipts : State) (covered : Covered past receipts) :
    Covered (advance before query reply past) (step query reply receipts) := by
  rcases query with (nativeQuery | current) | ((kernel | ⟨original, word⟩) | publicQuery)
  all_goals try exact covered
  case inr.inl.inr => exact root_covered before original word reply past receipts covered
  case inl.inr =>
    cases current
    all_goals try exact covered
    case authenticate pin packet =>
      cases reply
      all_goals try exact clear_covered past receipts none covered
      case ok result =>
        rcases result with ⟨events, outcome⟩
        cases outcome
        all_goals exact clear_covered past receipts _ covered
    case retain accepted =>
      rcases receipts with ⟨context, pending, retained⟩
      cases reply
      all_goals try exact covered
      case ok returned =>
        cases returned
        all_goals try exact covered
        case some handle =>
          cases context
          all_goals try exact covered
          case some authenticated =>
            cases pending
            all_goals try exact covered
            case some captured => exact retain_covered past authenticated captured retained accepted handle covered
/-- Exact descriptor provenance supplies a chronological bounded history position. -/
theorem hasRoot_index (past : List (WordRead T KemSK)) (root : Root) (captured : HasRoot past root) :
    ∃ index, ∃ bound : index < past.length,
      past[index].original = root.original ∧ past[index].word = root.word := by
  obtain ⟨entry, present, original, word⟩ := captured
  obtain ⟨index, bound, rfl⟩ := List.mem_iff_getElem.mp present
  exact ⟨index, bound, original, word⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.HasRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.HasRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.retain_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.retain_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.hasRoot_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.hasRoot_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.covered_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.covered_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.clear_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.clear_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.empty_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.empty_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.step_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.step_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.hasRoot_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.hasRoot_index

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.step_covered includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.retain_covered, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_covered, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.clear_covered]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_covered includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace]
