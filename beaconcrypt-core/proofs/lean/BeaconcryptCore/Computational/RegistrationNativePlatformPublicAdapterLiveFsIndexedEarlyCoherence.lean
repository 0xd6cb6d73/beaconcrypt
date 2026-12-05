-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord
/-! Exact word/actual observation coherence for the same live indexed callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyCoherence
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
local notation "wordReplies" => RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.replies
local notation "actualReplies" => RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.replies

/-- Actual and word callback interpretations retain the exact same optional-reply observation and full projected state. -/
theorem low_source (query : Nat × RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$>
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.real setup checks ambient selected pairs publicKey challenge selectedAccept candidate (.inl (.inl query))).run before =
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate (.inl (.inl query))).run (project before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.real,
    RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.actual,
    RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
    RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveRoot]
  rw [RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.new_replies,
    RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.new_replies]
  have same := RegistrationNativePlatformPublicAdapterArchivalWordModeTyped.low_source setup ambient selected pairs publicKey challenge candidate
    (exposed (n := n) (source := source) (KemSK := KemSK) selectedAccept (.inl (.inl query))) checks query.2 before
  have mapped := congrArg (fun program => (fun result => ((result.1, (actualReplies result.2).drop (actualReplies (project before)).length), result.2)) <$> program) same
  simp only [Functor.map_map, Prod.map_def, id_eq] at mapped ⊢
  simpa [RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyWordTrace.replies,
    RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyActualTrace.replies,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.evaluateRead, List.map_map, Function.comp_def] using mapped
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyCoherence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyCoherence.low_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarlyCoherence.low_source
