-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The observed live indexed template runs through the existing symbolic word family and ordinary Expand compiler. Equalities retain complete callback observations and the entire Word state; no observation is erased to obtain them. Source observation correspondence and the final forward-secrecy event remain separate transport obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec exposed liveWord)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (selectedAccept : Nat)

noncomputable def family : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK))
    (StateT (WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
      (OracleComp PqxdhCorrelatedExtractFamily.FamilySpec)) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.family setup ambient selected pairs publicKey challenge
    (exposed selectedAccept query)) (liveWord setup checks query)

noncomputable def real (candidate : MlKemSharedSecret) : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK))
    (StateT (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge
    candidate (exposed selectedAccept query)) (liveWord setup checks query)

/-- Each observed route has the same complete real-family interpretation, using its internally derived honest-root admission. -/
theorem query_real (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (candidate : MlKemSharedSecret) (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      ((family setup checks ambient selected pairs publicKey challenge selectedAccept query).run before) =
      (real setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before := by
  exact RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.admitted_program_real
    setup correct ambient selected pairs publicKey challenge candidate (exposed selectedAccept query)
    _ (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_query_admitted setup checks query) before

/-- One persistent correlated family realizes every adaptive live template program with its entire operational state. -/
theorem program_real (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (candidate : MlKemSharedSecret) (work : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      ((simulateQ (family setup checks ambient selected pairs publicKey challenge selectedAccept) work).run before) =
      (simulateQ (real setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run before := by
  exact simulateQ_StateT_compose (family setup checks ambient selected pairs publicKey challenge selectedAccept)
    (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
    (real setup checks ambient selected pairs publicKey challenge selectedAccept candidate)
    (query_real setup checks ambient selected pairs publicKey challenge selectedAccept correct candidate) work before

noncomputable def expandService : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK))
    (StateT (WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
      (OracleComp PqxdhCorrelatedExpand.RootSpec)) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge
    (exposed selectedAccept query)) (liveWord setup checks query)

/-- Ordinary Expand compilation preserves each complete live route, its observations and private root history. -/
theorem query_compile (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExpand.compile setup.hmac)
      ((expandService setup checks ambient selected pairs publicKey challenge selectedAccept query).run before) =
      (family setup checks ambient selected pairs publicKey challenge selectedAccept query).run before := by
  exact RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.program_compile
    setup ambient selected pairs publicKey challenge (exposed selectedAccept query) _ before

/-- Expand compilation commutes with the entire adaptive live template, retaining complete observations and mutable state. -/
theorem expand_compile (work : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExpand.compile setup.hmac)
      ((simulateQ (expandService setup checks ambient selected pairs publicKey challenge selectedAccept) work).run before) =
      (simulateQ (family setup checks ambient selected pairs publicKey challenge selectedAccept) work).run before := by
  exact simulateQ_StateT_compose (expandService setup checks ambient selected pairs publicKey challenge selectedAccept)
    (PqxdhCorrelatedExpand.compile setup.hmac)
    (family setup checks ambient selected pairs publicKey challenge selectedAccept)
    (query_compile setup checks ambient selected pairs publicKey challenge selectedAccept) work before

#guard_full_output_values family includes [
  RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
  RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed,
  RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.family]
#guard_full_output_values real includes [
  RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
  RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic]
#guard_full_output_values expandService includes [
  RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
  RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family]
#guard_full_output_values program_real includes [query_real,
  RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_query_admitted,
  RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.admitted_program_real]
#guard_full_output_values expand_compile includes [query_compile,
  RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.program_compile]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.query_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.query_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.query_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.query_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expand_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expand_compile
