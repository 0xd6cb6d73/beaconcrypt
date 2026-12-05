-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete
/-! Ordinary source callbacks preserve the original empty Test/fresh bookkeeping while appending their complete native receipts. This local source invariant supplies the genuine first-Test branch after honest registration and warm-up. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary handler)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend (runFrom)
open PqxdhSecretInputKdf (RootOutput HmacSha512)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Ledger := RegistrationNativeLedger.State
variable {n : Nat}

/-- No original secrecy operation has run: the ledger has no Test session or fresh message, and all complete native entries are ordinary. -/
def Clean (ledger : Ledger) : Prop :=
  ledger.ledger.test = none ∧ ledger.ledger.fresh = [] ∧
    (∀ entry ∈ ledger.transcript, entry.query.isLeft = true) ∧
    ∀ entry ∈ ledger.ledger.transcript, entry.query.isLeft = true

private theorem clean_record (ledger : Ledger) (clean : Clean ledger)
    (query : RegistrationNativeInterface.Spec.Domain) (reply : RegistrationNativeInterface.Spec.Range query) :
    Clean (RegistrationNativeLedger.record ledger ⟨.inl query, reply⟩) := by
  refine ⟨clean.1, clean.2.1, ?_, ?_⟩
  · intro entry member
    change entry ∈ ledger.transcript ++ [⟨.inl query, reply⟩] at member
    rcases List.mem_append.mp member with earlier | last
    · exact clean.2.2.1 entry earlier
    · simp only [List.mem_singleton] at last
      cases last
      rfl
  · intro entry member
    change entry ∈ ledger.ledger.transcript ++ [(RegistrationNativeInterface.Entry.mk (.inl query) reply).erase] at member
    rcases List.mem_append.mp member with earlier | last
    · exact clean.2.2.2 entry earlier
    · simp only [List.mem_singleton] at last
      cases last
      cases query <;> rfl

private theorem clean_typed {Value : Type} (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (work : OracleComp (Ordinary .P) Value)
    (before : Ledger) (clean : Clean before) (result : Value × Ledger)
    (supported : result ∈ support ((simulateQ (handler crypto wire serverKid bounds .P) work).run before)) :
    Clean result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      exact clean
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨reply, middle⟩, called, following⟩ := supported
      rw [RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.query, support_map] at called
      obtain ⟨original, _native, equal⟩ := called
      cases equal
      exact ih _ _ (clean_record before clean _ original) result following

private theorem source_supported {Value Native Platform : Type}
    (implementation : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT Native (StateT Platform ProbComp)))
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) (before : Native) (previous : Platform)
    (result : (Value × Native) × Platform)
    (supported : result ∈ support (((simulateQ implementation work).run before).run previous)) :
    result.1.1 ∈ support work := by
  apply support_simulateQ_run'_subset implementation.flattenStateT work (before, previous)
  rw [StateT.run'_eq, OracleComp.simulateQ_flattenStateT_run, bind_pure_comp,
    Functor.map_map, support_map]
  exact ⟨result, supported, rfl⟩

/-- Every supported actual original ordinary run preserves the first-Test branch, including all registration and zero/nonzero warm-up callbacks. -/
theorem ordinary_clean {Value : Type} (sharedTag : RootOutput) (hmac : HmacSha512)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (clean : Clean ledger) (work : OracleComp (Ordinary .P) Value)
    (before : RegistrationNativeExperiment.State n Unit control) (previous : Unit)
    (result : ((Value × Ledger) × RegistrationNativeExperiment.State n Unit control) × Unit)
    (supported : result ∈ support (runFrom sharedTag hmac created owned bounds ledger work before previous)) :
    Clean result.1.1.2 := by
  apply clean_typed _ _ bounds work ledger clean result.1.1
  exact source_supported _ _ before previous result supported

private theorem no_first_test (transcript : List PqxdhDeploymentInterface.Entry)
    (ordinary : ∀ entry ∈ transcript, entry.query.isLeft = true) :
    PqxdhRecordLiftIdeal.firstTest transcript = none := by
  induction transcript with
  | nil => rfl
  | cons entry tail ih =>
      have head := ordinary entry (by simp)
      have rest : ∀ entry ∈ tail, entry.query.isLeft = true := fun selected member => ordinary selected (by simp [member])
      rcases entry with ⟨query, reply⟩
      cases query with
      | inl core =>
          simpa only [PqxdhRecordLiftIdeal.firstTest, List.findSome?_cons,
            PqxdhRecordLiftIdeal.admissibleTest] using ih rest
      | inr secrecy => cases head

/-- The original transcript admission predicate admits the first actual Test after an ordinary-only source prefix; its two byte-message conditions are explicit local cuts. -/
theorem first_test_admitted {Reader Response : Type} (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (ledger : Ledger) (clean : Clean ledger) (handle : PqxdhDeploymentInterface.Handle)
    (left right : Pqxdh.Bytes) (admissible : PqxdhDeploymentSecrecy.Admissible left right) :
    PqxdhRecordLiftIdeal.AdmittedTest crypto codec serverKid ledger.ledger.transcript handle left right := by
  refine ⟨admissible, ?_⟩
  intro first earlier
  rw [no_first_test ledger.ledger.transcript clean.2.2.2] at earlier
  cases earlier

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger.Clean' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger.Clean

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger.ordinary_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger.ordinary_clean

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger.first_test_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger.first_test_admitted
