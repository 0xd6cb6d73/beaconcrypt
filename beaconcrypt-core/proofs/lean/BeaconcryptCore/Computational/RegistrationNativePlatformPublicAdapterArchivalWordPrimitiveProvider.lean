-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives
import BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarly
/-! The actual early ordinary-KEM provider is paired with the complete native/classical ambient state. The executable provider has no candidate in its state; evaluation restores its actual key pool, transcript and getter phase. Root evaluation here is the real source comparison branch, separate from the candidate-free correlated-family client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider
open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
variable {I KemSK T : Type} {base : OracleSpec I}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK
abbrev ActualSpec := RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK
abbrev State := T × RegistrationNativeSecretWordKemProvider.State KemSK
abbrev ActualState := T × (PqxdhLiveKemBirth.Pool KemSK × RegistrationNativeKemSwitchSource.Phase)

def project (candidate : MlKemSharedSecret) (before : State (T := T) (KemSK := KemSK)) : ActualState (T := T) (KemSK := KemSK) :=
  (before.1, RegistrationNativeSecretWordKemProvider.evalState candidate before.2)

def evalQuery (candidate : MlKemSharedSecret) : (Spec (KemSK := KemSK)).Domain → (ActualSpec (KemSK := KemSK)).Domain
  | .inl query => .inl query
  | .inr selected => .inr (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request selected.1 selected.2 candidate)

def evalReply (candidate : MlKemSharedSecret) : (query : (Spec (KemSK := KemSK)).Domain) →
    (Spec (KemSK := KemSK)).Range query → (ActualSpec (KemSK := KemSK)).Range (evalQuery candidate query)
  | .inl (.inl _), reply => reply
  | .inl (.inr (.inl .create)), reply => reply
  | .inl (.inr (.inl (.reveal _))), reply => reply
  | .inl (.inr (.inl (.decapsulate _ _))), reply => reply.map (Word.eval candidate)
  | .inl (.inr (.inr _)), reply => (reply.1, reply.2.eval candidate)
  | .inr _, reply => reply

noncomputable def symbolic (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    QueryImpl (Spec (KemSK := KemSK)) (StateT (State (T := T) (KemSK := KemSK)) ProbComp)
  | .inl (.inl query) => fun before => (fun result => (result.1, (result.2, before.2))) <$> (other query).run before.1
  | .inl (.inr query) => fun before => (fun result => (result.1, (before.1, result.2))) <$>
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge (.inr query)).run before.2
  | .inr root => pure (.Some (RegistrationAgreementShared.rootResponse setup.source.crypto
      (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request root.1 root.2 candidate)))

noncomputable def actual (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    QueryImpl (ActualSpec (KemSK := KemSK)) (StateT (ActualState (T := T) (KemSK := KemSK)) ProbComp)
  | .inl (.inl query) => fun before => (fun result => (result.1, (result.2, before.2))) <$> (other query).run before.1
  | .inl (.inr query) => fun before => (fun result => (result.1, (before.1, result.2))) <$>
      (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate (.inr query)).run before.2
  | .inr request => pure (.Some (RegistrationAgreementShared.rootResponse setup.source.crypto request))

/-- The actual early KEM provider restores every typed reply, complete native ambient state, generated pool/transcript and getter phase at each evaluated word query. -/
theorem query_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (query : (Spec (KemSK := KemSK)).Domain) (before : State (T := T) (KemSK := KemSK)) :
    (fun result => (evalReply candidate query result.1, project candidate result.2)) <$>
      (symbolic setup other selected pairs publicKey challenge candidate query).run before =
      (actual setup other selected pairs publicKey challenge candidate (evalQuery candidate query)).run (project candidate before) := by
  rcases query with (otherQuery | kemQuery) | root
  · simp only [symbolic, actual, evalQuery, evalReply, project, StateT.run, Functor.map_map]
  · have same := congrArg (Functor.map (fun result => (result.1, (before.1, result.2))))
      (RegistrationNativeSecretWordKemEarly.query_source setup.baseImpl setup.kem selected pairs publicKey challenge candidate (.inr kemQuery) before.2)
    rcases kemQuery with poolQuery | key
    all_goals try cases poolQuery
    all_goals simpa only [symbolic, actual, evalQuery, evalReply, project, StateT.run, Functor.map_map,
      RegistrationNativeSecretWordKemProvider.evalReply, RegistrationNativeSecretWordKemPool.reply, Prod.map_def, id_eq] using same
  · rfl

private theorem server_encapsulate (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (key : core.option.Option (Array Std.U8 1184#usize)) (word : Word) (before : State (T := T) (KemSK := KemSK)) :
    (fun result => (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalReply candidate (.encapsulate key, word) result.1,
      project candidate result.2)) <$> (simulateQ (symbolic setup other selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks (.encapsulate key, word))).run before =
      (simulateQ (actual setup other selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer checks (.encapsulate key))).run (project candidate before) := by
  cases key with
  | none => rfl
  | some key =>
    by_cases admitted : checks.kemKey (RegistrationRootInput.pqKey key) = true
    · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer, RegistrationNativeKemInterface.server,
        admitted, ite_true, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate,
        RegistrationNativeKemInterface.encapsulate, simulateQ_map, simulateQ_spec_query, StateT.run_map,
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old, Functor.map_map]
      have same := query_source setup other selected pairs publicKey challenge candidate (.inl (.inr (.inr (RegistrationRootInput.pqKey key)))) before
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
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.QueryCoupling candidate (project candidate)
      (actual setup other selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer checks)
      (symbolic setup other selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks) := by
  rintro ⟨query, word⟩ before
  cases query with
  | encapsulate key => exact server_encapsulate setup other selected pairs publicKey challenge candidate checks key word before
  | decapsulate ciphertext => rfl
  | root request => rfl
  | convertPublic key | convertSecret role | generate role | dh request =>
    simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer, RegistrationNativeKemInterface.server,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other,
      RegistrationNativeKemInterface.other, simulateQ_spec_query, symbolic, actual, project, StateT.run,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalQuery,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalReply, Functor.map_map, id_eq]

private theorem beacon_decapsulate (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (handle : Option Nat)
    (ciphertext : core.option.Option (Array Std.U8 1088#usize)) (word : Word) (before : State (T := T) (KemSK := KemSK)) :
    (fun result => (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalReply candidate (.decapsulate ciphertext, word) result.1,
      project candidate result.2)) <$> (simulateQ (symbolic setup other selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon handle (.decapsulate ciphertext, word))).run before =
      (simulateQ (actual setup other selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon handle (.decapsulate ciphertext))).run (project candidate before) := by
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
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.QueryCoupling candidate (project candidate)
      (actual setup other selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon handle)
      (symbolic setup other selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon handle) := by
  rintro ⟨query, word⟩ before
  cases query with
  | encapsulate key => rfl
  | decapsulate ciphertext => exact beacon_decapsulate setup other selected pairs publicKey challenge candidate handle ciphertext word before
  | root request => rfl
  | convertPublic key | convertSecret role | generate role | dh request =>
    simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon, RegistrationNativeKemInterface.beacon,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other,
      RegistrationNativeKemInterface.other, simulateQ_spec_query, symbolic, actual, project, StateT.run,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalQuery,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evalReply, Functor.map_map, id_eq]

/-- The actual early-provider Server execution is the evaluated candidate-free word controller, retaining the whole native ambient state and generated private provider history. -/
theorem server_execution (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (before : State (T := T) (KemSK := KemSK)) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.output candidate (project candidate) <$>
      (simulateQ (symbolic setup other selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks)
        (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated)).run before =
      (simulateQ (actual setup other selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualServer checks)
        (RegistrationAgreementExecutor.server control status authenticated)).run (project candidate before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.server candidate (project candidate) _ _
    (server_coupled setup other selected pairs publicKey challenge candidate checks) control status authenticated before

/-- The actual early-provider Beacon execution preserves exact selected-handle/ciphertext decapsulation, every failed admission, and the complete native/provider poststate. -/
theorem beacon_execution (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (handle : Option Nat)
    (authenticated : registration.AuthenticatedResponse) (before : State (T := T) (KemSK := KemSK)) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.output candidate (project candidate) <$>
      (simulateQ (symbolic setup other selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon handle)
        (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run before =
      (simulateQ (actual setup other selected pairs publicKey challenge candidate ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon handle)
        (RegistrationAgreementExecutor.beacon authenticated)).run (project candidate before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.beacon candidate (project candidate) _ _
    (beacon_coupled setup other selected pairs publicKey challenge candidate handle) authenticated before

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.server_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.server_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.beacon_coupled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.beacon_coupled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.server_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.server_execution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.beacon_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.beacon_execution

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider
