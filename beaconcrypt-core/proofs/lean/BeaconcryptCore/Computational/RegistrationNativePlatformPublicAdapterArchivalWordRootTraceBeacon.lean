-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTrace
/-! A joint private trace records the actual root request, pre-call native/provider state and exact real Extract/Expand receipt. The word trace keeps the original descriptor before clearing. Evaluation projects that trace directly to source requests; no relation is inferred from equal returned roots or tokens. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBeacon
open PqxdhKemIndCca
open PqxdhSecretInputKdf
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider (evalQuery evalReply)
variable {I KemSK T : Type} {base : OracleSpec I}
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (State actual symbolic project query_source)

private theorem beacon_decapsulate (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (handle : Option Nat)
    (ciphertext : core.option.Option (Array Std.U8 1088#usize)) (word : Word) (before : State (T := T) (KemSK := KemSK)) :
    (fun result => (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalReply candidate (.decapsulate ciphertext, word) result.1,
      project setup.hmac candidate result.2)) <$> (simulateQ (symbolic setup other selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon handle (.decapsulate ciphertext, word))).run before =
      (simulateQ (actual setup other selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon handle (.decapsulate ciphertext))).run (project setup.hmac candidate before) := by
  cases ciphertext with
  | none => rfl
  | some ciphertext =>
    cases handle with
    | none => rfl
    | some handle =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon, RegistrationNativeKemInterface.beacon,
        simulateQ_map, simulateQ_spec_query, StateT.run_map,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old, Functor.map_map]
      have same := query_source setup other selected pairs publicKey challenge candidate
        (.inl (.inr (.inl (.decapsulate handle (PqxdhPhase2InputBytes.ciphertext ciphertext))))) before
      dsimp only [evalQuery, evalReply] at same
      rw [← same, Functor.map_map]
      congr 1
      funext result
      cases result.1 <;> rfl

/-- The concrete early ordinary-KEM provider instantiates the operational Beacon driver coupling while retaining its complete native ambient and private pool/transcript state. -/
theorem beacon_coupled (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (handle : Option Nat) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.QueryCoupling candidate (project setup.hmac candidate)
      (actual setup other selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon handle)
      (symbolic setup other selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon handle) := by
  rintro ⟨query, word⟩ before
  cases query with
  | encapsulate key => rfl
  | decapsulate ciphertext => exact beacon_decapsulate setup other selected pairs publicKey challenge candidate handle ciphertext word before
  | root request => exact query_source setup other selected pairs publicKey challenge candidate (.inr (request, word)) before
  | convertPublic key | convertSecret role | generate role | dh request =>
    simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon, RegistrationNativeKemInterface.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other,
      RegistrationNativeKemInterface.other, simulateQ_spec_query, symbolic, actual, project, RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actualTrace,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual, StateT.run,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalQuery,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalReply, Functor.map_map, id_eq]

/-- The actual early-provider Beacon execution preserves exact selected-handle/ciphertext decapsulation, every failed admission, and the complete native/provider poststate. -/
theorem beacon_execution (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (handle : Option Nat)
    (authenticated : registration.AuthenticatedResponse) (before : State (T := T) (KemSK := KemSK)) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.output candidate (project setup.hmac candidate) <$>
      (simulateQ (symbolic setup other selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon handle)
        (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run before =
      (simulateQ (actual setup other selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon handle)
        (RegistrationAgreementExecutor.beacon authenticated)).run (project setup.hmac candidate before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.beacon candidate (project setup.hmac candidate) _ _
    (beacon_coupled setup other selected pairs publicKey challenge candidate handle) authenticated before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBeacon.beacon_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBeacon.beacon_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBeacon.beacon_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBeacon.beacon_execution
