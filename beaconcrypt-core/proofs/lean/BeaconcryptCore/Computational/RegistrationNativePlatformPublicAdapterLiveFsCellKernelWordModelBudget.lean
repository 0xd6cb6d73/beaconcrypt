-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient
/-! Same-run source descriptor coverage under arbitrary actual root-model replies. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBudget
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord (Covered step_covered)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

/-- One actual Word root query may append one chronological fixed-label read. -/
def cost (query : (WordSpec).Domain) : Nat := match query with
  | .inr (.inl (.inr _)) => 1
  | _ => 0

/-- The source query budget bounds the whole recorded WordRead history, including repeated coordinates. -/
theorem program_bound {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (work : OracleComp WordSpec Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (KemSK := KemSK)) cap)
    (before : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (result : Value × (ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed)) work).run before)) :
    result.2.1.1.2.2.length ≤ before.1.1.2.2.length + cap := by
  let impl := RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed)
  have bound0 : result.2.1.1.2.2.length ≤ before.1.1.2.2.length + (0 + cap) := by
    apply RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.counted impl (cost (n := n) (source := source) (E := E) (KemSK := KemSK))
      (fun query => by rcases query with (ambientQuery | ((ordinary | rootQuery) | publicQuery)) <;> simp [cost])
      (fun k (state : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) => state.1.1.2.2.length ≤ before.1.1.2.2.length + k)
      (by intro k d state h; omega) ?_ work cap ?_ 0 before (by simp) result supported
    · intro query k state prior actual reached
      have actualSource := RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported
        (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed)
        query state actual reached
      have history := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_history setup ambient selected pairs publicKey challenge candidate exposed root
        query state.1 (actual.1, actual.2.1) actualSource.1
      rw [history]
      rcases query with ambientQuery | ((ordinary | ⟨request, word⟩) | publicQuery)
      all_goals simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance, cost]
      all_goals try exact prior
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace]
      split <;> simp_all only [List.length_append, List.length_singleton] <;> omega
    · apply IsQueryBoundP.of_imp _ bounded
      intro query counted
      rcases query with ambientQuery | ((ordinary | rootQuery) | publicQuery) <;>
        simp_all [cost, RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery]
  simpa only [Nat.zero_add] using bound0

#guard_full_output_values program_bound includes [RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.counted, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_history]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBudget
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBudget.cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBudget.cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBudget.program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBudget.program_bound
