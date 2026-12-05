-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory
/-! Same-run source descriptor coverage under arbitrary actual root-model replies. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelCoverage
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord (Covered step_covered)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

/-- Each actual receipt update and chronological WordRead use the same query and reply. -/
theorem query_covered (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (query : (WordSpec).Domain) (before : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (covered : Covered before.1.1.2.2 before.2)
    (result : (WordSpec).Range query × (ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed) query).run before)) :
    Covered result.2.1.1.2.2 result.2.2 := by
  have actual := RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed)
    query before result supported
  have history := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_history setup ambient selected pairs publicKey challenge candidate exposed root
    query before.1 (result.1, result.2.1) actual.1
  dsimp only at history
  simpa only [history, actual.2] using step_covered (before.1.1.1, before.1.1.2.1) query result.1 before.1.1.2.2 before.2 covered

/-- Any adaptive instrumented Word program preserves same-run descriptor coverage. -/
theorem program_covered {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (work : OracleComp WordSpec Value) (before : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (covered : Covered before.1.1.2.2 before.2)
    (result : Value × (ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed)) work).run before)) :
    Covered result.2.1.1.2.2 result.2.2 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed))
    (fun state => Covered state.1.1.2.2 state.2)
    (fun query state prior reached called => query_covered setup ambient selected pairs publicKey challenge candidate exposed root query state prior reached called)
    work before covered result supported

#guard_full_output_values query_covered includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_history, RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.step_covered, RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported]
#guard_full_output_values program_covered includes [query_covered]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelCoverage
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelCoverage.query_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelCoverage.query_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelCoverage.program_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelCoverage.program_covered
