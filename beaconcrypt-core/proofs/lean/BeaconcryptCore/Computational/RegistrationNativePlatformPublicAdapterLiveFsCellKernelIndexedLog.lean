-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelModeLog
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord
/-! The complete live indexed root client has the same private WordRead coordinate history and family-query log. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelIndexedLog
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec exposed liveWord)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (labels)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog (handler)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (selectedAccept : Nat)

/-- One indexed callback records exactly the family labels in its own pre-clear Word history. -/
theorem query_log (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ handler ((RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected pairs publicKey challenge selectedAccept query).run before)).run (labels before.2.2) =
      (fun result => (result, labels result.2.2.2)) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected pairs publicKey challenge selectedAccept query).run before := by
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelModeLog.program_log setup ambient selected pairs publicKey challenge
    (exposed selectedAccept query) (liveWord setup checks query) before

/-- The original complete adaptive indexed template preserves that same chronology. -/
theorem program_log (work : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ handler ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected pairs publicKey challenge selectedAccept) work).run before)).run (labels before.2.2) =
      (fun result => (result, labels result.2.2.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected pairs publicKey challenge selectedAccept) work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp [StateT.run_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind]
    rw [query_log setup checks ambient selected pairs publicKey challenge selectedAccept query before, bind_map_left, map_bind]
    exact bind_congr fun result => ih result.1 result.2

#guard_full_output_values query_log includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelModeLog.program_log]
#guard_full_output_values program_log includes [query_log]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelIndexedLog

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelIndexedLog.query_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelIndexedLog.query_log

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelIndexedLog.program_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelIndexedLog.program_log
