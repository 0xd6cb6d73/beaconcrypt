-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface
/-! A selected public Accept uses the existing early getter; every other Accept gets the actual ordinary encapsulation as a literal Word. All modes retain early selected-handle exact-ciphertext decapsulation protection, full Native/platform state and original root receipts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeKernel
open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider (evalQuery evalReply)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (State ActualState project)
variable {I KemSK T : Type} {base : OracleSpec I}

noncomputable def symbolic (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK)
      (StateT (State (T := T) (KemSK := KemSK)) ProbComp)
  | .inl (.inr (.inr key)) => if exposed then
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup other selected pairs publicKey challenge candidate (.inl (.inr (.inr key)))
    else StateT.lift (Prod.map id Word.literal <$>
      simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key))
  | query => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup other selected pairs publicKey challenge candidate query

noncomputable def actual (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK)
      (StateT (ActualState (T := T) (KemSK := KemSK)) ProbComp)
  | .inl (.inr (.inr key)) => if exposed then
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual setup other selected pairs publicKey challenge candidate (.inl (.inr (.inr key)))
    else StateT.lift (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key))
  | query => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual setup other selected pairs publicKey challenge candidate query

/-- Both selected and ordinary modes retain the complete actual primitive reply and Native/platform/pool/root-trace projection; ordinary encapsulation leaves the getter phase unchanged. -/
theorem query_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State (T := T) (KemSK := KemSK)) :
    (fun result => (evalReply candidate query result.1, project setup.hmac candidate result.2)) <$>
      (symbolic setup other selected pairs publicKey challenge candidate exposed query).run before =
      (actual setup other selected pairs publicKey challenge candidate exposed (evalQuery candidate query)).run
        (project setup.hmac candidate before) := by
  rcases query with (ordinaryQuery | (poolQuery | key)) | request
  · exact RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.query_source setup other selected pairs publicKey challenge candidate _ before
  · exact RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.query_source setup other selected pairs publicKey challenge candidate _ before
  · cases exposed with
    | true => exact RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.query_source setup other selected pairs publicKey challenge candidate _ before
    | false =>
      simp only [symbolic, actual, evalQuery, evalReply, Bool.false_eq_true, ite_false,
        StateT.run_lift, bind_pure_comp, Functor.map_map]
      rfl
  · exact RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.query_source setup other selected pairs publicKey challenge candidate _ before

private theorem server_encapsulate (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks)
    (key : core.option.Option (Array Std.U8 1184#usize)) (word : Word) (before : State (T := T) (KemSK := KemSK)) :
    (fun result => (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalReply candidate (.encapsulate key, word) result.1,
      project setup.hmac candidate result.2)) <$> (simulateQ (symbolic setup other selected pairs publicKey challenge candidate exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks (.encapsulate key, word))).run before =
      (simulateQ (actual setup other selected pairs publicKey challenge candidate exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer checks (.encapsulate key))).run (project setup.hmac candidate before) := by
  cases key with
  | none => rfl
  | some key =>
    by_cases admitted : checks.kemKey (RegistrationRootInput.pqKey key) = true
    · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer, RegistrationNativeKemInterface.server,
        admitted, ite_true, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate,
        RegistrationNativeKemInterface.encapsulate, simulateQ_map, simulateQ_spec_query, StateT.run_map,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old, Functor.map_map]
      have same := query_source setup other selected pairs publicKey challenge candidate exposed (.inl (.inr (.inr (RegistrationRootInput.pqKey key)))) before
      dsimp only [evalQuery, evalReply] at same
      rw [← same, Functor.map_map]
      congr 1
    · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer, RegistrationNativeKemInterface.server,
        admitted]
      rfl



/-- The concrete early ordinary-KEM provider instantiates the operational Server driver coupling while retaining its complete native ambient and private pool/transcript state. -/
theorem server_coupled (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.QueryCoupling candidate (project setup.hmac candidate)
      (actual setup other selected pairs publicKey challenge candidate exposed ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer checks)
      (symbolic setup other selected pairs publicKey challenge candidate exposed ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks) := by
  rintro ⟨query, word⟩ before
  cases query with
  | encapsulate key => exact server_encapsulate setup other selected pairs publicKey challenge candidate exposed checks key word before
  | decapsulate ciphertext => rfl
  | root request => exact query_source setup other selected pairs publicKey challenge candidate exposed (.inr (request, word)) before
  | convertPublic key | convertSecret role | generate role | dh request =>
    exact RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.server_coupled setup other selected pairs publicKey challenge candidate checks _ before


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.server_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.server_coupled

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeKernel
