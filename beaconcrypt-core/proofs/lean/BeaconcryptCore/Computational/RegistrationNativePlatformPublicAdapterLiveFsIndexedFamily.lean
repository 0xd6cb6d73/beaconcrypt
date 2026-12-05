-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyCoherence
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeReveal
/-! Source transport for the indexed live family, including private callback observations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec exposed)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (selectedAccept : Nat) (candidate : MlKemSharedSecret)
local notation "project" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate

theorem query_source (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$>
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.real setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before =
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run (project before) := by
  rcases query with ((⟨ordinal, low⟩ | (get | post)) | handle)
  · exact RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyCoherence.low_source setup checks ambient selected pairs publicKey challenge selectedAccept candidate (ordinal, low) before
  · simpa only [RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.real,
      RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.actual,
      RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_nonlow,
      RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.root_nonlow,
      exposed, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.real,
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.actual,
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed] using
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.query_source setup checks ambient selected pairs publicKey challenge selectedAccept candidate (.inr (.inl get)) before
  · simpa only [RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.real,
      RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.actual,
      RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_nonlow,
      RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.root_nonlow,
      exposed, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.real,
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.actual,
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed] using
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.query_source setup checks ambient selected pairs publicKey challenge selectedAccept candidate (.inr (.inr post)) before
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.real,
      RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.actual,
      RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
      RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveRoot,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed]
    convert RegistrationNativePlatformPublicAdapterLiveFsRootFreeReveal.reveal_source setup
      (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient) selected pairs publicKey challenge candidate
      (exposed (n := n) (source := source) (KemSK := KemSK) selectedAccept (.inr handle)) handle before using 1 <;>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
        RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration, Prod.map_def, id_eq]; rfl

/-- The same persistent family transports an arbitrary internal adaptive template and its complete state. -/
theorem program_source (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$>
      simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.family setup checks ambient selected pairs publicKey challenge selectedAccept) work).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run (project before) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.program_real setup checks ambient selected pairs publicKey challenge selectedAccept correct]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ _
    (query_source setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work before

/-- The reduction's template is internal: it may use private observations to maintain its own state. -/
noncomputable def client (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (template : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Bool) :
    OracleComp PqxdhCorrelatedExtractFamily.FamilySpec Bool := do
  let before ← PqxdhCorrelatedExtractFamily.coins initial
  Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.family setup checks ambient selected pairs publicKey challenge selectedAccept) template).run before

/-- Realizing the family produces the actual source execution of the identical internal template. -/
theorem client_real (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (template : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Bool) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      (client setup checks ambient selected pairs publicKey challenge selectedAccept initial template) = (do
        let before ← initial
        Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate) template).run (project before)) := by
  simp only [client, simulateQ_bind, PqxdhCorrelatedExtractFamily.coins_real, simulateQ_map]
  apply bind_congr
  intro before
  have same := congrArg (Functor.map Prod.fst)
    (program_source setup checks ambient selected pairs publicKey challenge selectedAccept candidate correct template before)
  simpa only [Functor.map_map, Prod.map_def, id_eq] using same


#guard_full_output_values query_source includes [
  RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyCoherence.low_source,
  RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.query_source,
  RegistrationNativePlatformPublicAdapterLiveFsRootFreeReveal.reveal_source]
#guard_full_output_values program_source includes [query_source,
  RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.program_real]
#guard_full_output_values client_real includes [program_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.client_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.client_real
