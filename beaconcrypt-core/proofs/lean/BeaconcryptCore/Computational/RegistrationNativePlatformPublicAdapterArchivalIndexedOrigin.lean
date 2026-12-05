-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootCovered
/-! Every retained token's original Word descriptor occurs in the same complete actual source root Read history. The joint source witness keeps actual native/provider state, selected occurrence capacity and ordered original reads, without root-value injectivity. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedOrigin
open PqxdhKemIndCca PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalIndexedFamily (Spec word exposed)
open RegistrationNativePlatformPublicAdapterArchivalIndexedRetained (service cold)
open RegistrationNativePlatformPublicAdapterArchivalWordRootCovered (Covered Seen)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (selectedAccept : Nat) (candidate : MlKemSharedSecret)

/-- Each complete indexed source callback derives original-request occurrence coverage internally, on every supported native result. -/
theorem query_covered (query : (Spec (n := n) (source := source)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × State)
    (result : (Spec (n := n) (source := source)).Range query × (WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × State))
    (prior : Covered before.1.2.2 before.2)
    (supported : result ∈ support ((service setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before)) :
    Covered result.2.1.2.2 result.2.2 :=
  RegistrationNativePlatformPublicAdapterArchivalWordRootCovered.program_covered setup ambient selected pairs publicKey challenge candidate
    (exposed selectedAccept query) (word setup checks query)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.query_admitted setup checks query) before result prior supported

/-- Arbitrary adaptive indexed execution keeps each retained descriptor in the exact same ordered original root history. -/
theorem program_covered (work : OracleComp (Spec (n := n) (source := source)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × State)
    (result : Value × (WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × State))
    (prior : Covered before.1.2.2 before.2)
    (supported : result ∈ support ((simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run before)) :
    Covered result.2.1.2.2 result.2.2 := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query _ (fun current => Covered current.1.2.2 current.2)
    _ work before prior result supported
  intro query current ready reached called
  exact query_covered setup checks ambient selected pairs publicKey challenge selectedAccept candidate query current reached ready called

/-- Cold actual execution establishes occurrence coverage with no pending-root or caller representation premise. -/
theorem cold_covered (work : OracleComp (Spec (n := n) (source := source)) Value)
    (native : Native (n := n) (source := source) (P := P))
    (result : Value × (WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × State))
    (supported : result ∈ support ((simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run (cold native))) :
    Covered result.2.1.2.2 result.2.2 := by
  apply program_covered setup checks ambient selected pairs publicKey challenge selectedAccept candidate work (cold native) result _ supported
  exact ⟨(fun _ pending => nomatch pending), fun _ member => nomatch member⟩

def Origins (hidden : MlKemSharedSecret)
    (reads : List RegistrationNativePlatformPublicAdapterArchivalRootService.Read) (receipts : State) : Prop :=
  ∀ binding ∈ receipts.retained, ∃ read ∈ reads,
    read.request = RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request binding.root.original binding.root.word hidden

private theorem seen_source (hmac : HmacSha512) (hidden : MlKemSharedSecret)
    (past : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (reads : List RegistrationNativePlatformPublicAdapterArchivalRootService.Read)
    (same : (past.map (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.evaluateRead hmac hidden)).map
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualRead.read = reads)
    (root : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Root) (seen : Seen past root) :
    ∃ read ∈ reads, read.request = RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request root.original root.word hidden := by
  obtain ⟨entry, member, original, word⟩ := seen
  refine ⟨(RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.evaluateRead hmac hidden entry).read, ?_, ?_⟩
  · rw [← same]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨entry, member, rfl⟩, rfl⟩
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.evaluateRead, original, word]

/-- The same complete actual source Book execution jointly supplies native token/root receipts, the original192-byte request for every retained token, and at most one Server atom origin. No output-root uniqueness or caller whole-run relation is used. -/
theorem cold_lift (correct : SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp (Spec (n := n) (source := source)) Value)
    (native : Native (n := n) (source := source) (P := P))
    (book : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book)
    (result : Value × RegistrationNativePlatformPublicAdapterArchivalIndexedBook.State (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalIndexedBook.service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run
        (RegistrationNativePlatformPublicAdapterArchivalIndexedBook.cold native book))) :
    ∃ (wordAfter : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) (receipts : State),
      (result.1, (wordAfter, receipts)) ∈ support ((simulateQ
        (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run (cold native)) ∧
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.traceProject
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate wordAfter) =
          RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.bookProject result.2 ∧
      RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.atoms receipts ≤ 1 ∧
      Origins candidate result.2.2.2 receipts := by
  obtain ⟨wordAfter, receipts, retained, same, capacity⟩ :=
    RegistrationNativePlatformPublicAdapterArchivalIndexedBook.cold_lift setup checks ambient selected pairs publicKey challenge selectedAccept candidate
      correct work native book result supported
  refine ⟨wordAfter, receipts, retained, same, capacity, ?_⟩
  have covered := cold_covered setup checks ambient selected pairs publicKey challenge selectedAccept candidate work native (result.1, (wordAfter, receipts)) retained
  have reads : (wordAfter.2.2.map (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.evaluateRead setup.hmac candidate)).map
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualRead.read = result.2.2.2 := congrArg Prod.snd same
  intro binding member
  exact seen_source setup.hmac candidate wordAfter.2.2 result.2.2.2 reads binding.root (covered.2 binding member)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedOrigin.query_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedOrigin.query_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedOrigin.program_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedOrigin.program_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedOrigin.cold_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedOrigin.cold_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedOrigin.cold_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedOrigin.cold_lift

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedOrigin
