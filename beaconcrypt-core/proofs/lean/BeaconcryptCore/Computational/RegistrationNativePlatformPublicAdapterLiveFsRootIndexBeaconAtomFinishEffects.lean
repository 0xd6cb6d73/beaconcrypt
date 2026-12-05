-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBudget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishGetter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishTail
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishKeys
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement
/-! Concrete query history converts source root-query bounds and source admission certificates into exact properties of newly appended reads. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp)) (exposed : Bool)
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed

local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Read" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead (Native (n := n) (source := source) (P := P)) KemSK
local notation "RootQuery" => RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (KemSK := KemSK)
local notation "Admitted" => RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted (KemSK := KemSK)

theorem model_program_bound {Value : Type} (work : OracleComp WordSpec Value) (cap : Nat)
    (bounded : work.IsQueryBoundP RootQuery cap) (before after : ModelState) (reply : Value)
    (called : (reply, after) ∈ support ((simulateQ modelService work).run before)) :
    after.1.2.2.length ≤ before.1.2.2.length + cap := by
  let empty : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State := ⟨none, none, []⟩
  rw [← RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase modelService work (before, empty)] at called
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
  cases same
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBudget.program_bound
    setup ambient selected pairs publicKey challenge candidate exposed root work cap bounded (before, empty) actual reached

private theorem query_admitted_history (query : (WordSpec).Domain) (valid : Admitted query)
    (before : ModelState) (result : (WordSpec).Range query × ModelState)
    (called : result ∈ support ((modelService query).run before)) :
    ∃ fresh : List Read, result.2.1.2.2 = before.1.2.2 ++ fresh ∧
      ∀ read ∈ fresh, RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted read.original := by
  have history := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory.query_history
    setup ambient selected pairs publicKey challenge candidate exposed root query before result called
  rcases query with ambientQuery | ((ordinary | ⟨request, word⟩) | publicQuery)
  all_goals simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.advance] at history
  all_goals try exact ⟨[], by simpa only [List.append_nil] using history, by simp⟩
  by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
  · refine ⟨[⟨(before.1.1, before.1.2.1), request, word, result.1⟩], ?_, ?_⟩
    · simpa only [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, fixed, ite_true] using history
    · intro read member
      have same : read = ⟨(before.1.1, before.1.2.1), request, word, result.1⟩ := List.mem_singleton.mp member
      cases same
      exact valid
  · exact ⟨[], by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, fixed, ite_false, List.append_nil] using history, by simp⟩

theorem model_program_admitted {Value : Type} (work : OracleComp WordSpec Value)
    (valid : work.AllQueriesSatisfy Admitted) (before after : ModelState) (reply : Value)
    (called : (reply, after) ∈ support ((simulateQ modelService work).run before)) :
    ∃ fresh : List Read, after.1.2.2 = before.1.2.2 ++ fresh ∧
      ∀ read ∈ fresh, RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted read.original := by
  induction work using OracleComp.inductionOn generalizing before after reply with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called
    exact ⟨[], (List.append_nil _).symm, by simp⟩
  | query_bind query next ih =>
    have allowed := (allQueriesSatisfy_query_bind_iff _ _ _).mp valid
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨answer, middle⟩, first, rest⟩ := called
    obtain ⟨initial, changed, firstValid⟩ := query_admitted_history setup ambient selected pairs publicKey challenge candidate root exposed query allowed.1 before (answer, middle) first
    obtain ⟨later, final, lastValid⟩ := ih answer (allowed.2 answer) middle after reply rest
    refine ⟨initial ++ later, ?_, ?_⟩
    · rw [final, changed, List.append_assoc]
    · intro read member
      rcases List.mem_append.mp member with first | last
      · exact firstValid read first
      · exact lastValid read last

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.model_program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.model_program_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.model_program_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.model_program_admitted
