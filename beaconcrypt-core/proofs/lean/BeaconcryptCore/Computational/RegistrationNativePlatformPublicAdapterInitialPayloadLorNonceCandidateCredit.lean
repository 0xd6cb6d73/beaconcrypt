-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordAliasClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildCredit
import BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomServerCredit
/-! The actual corrected-platform symbolic frontend and native interpreter carry an erasable private spent-credit counter. The concrete typed Build consumes exactly the credit of the token moved before transcript AD hashing, including every subsequent failure. This file exposes the concrete source state and counter erasure, without assuming a step invariant. The Accept and quiet callback cases needed for the complete one-atom execution theorem are separate remaining obligations. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWord (Key)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativeSecretWordAtomServerCredit (credit cost)
variable {n : Nat} {I KemSK Platform E : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (route : RawCtxServerRouting.SenderDecoder) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (input : Message → Option Key) (inside : RegistrationNativeSuffixKeyPrf.Prefix → Bool)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))

abbrev State (n : Nat) (KemSK Platform : Type) (source : RegistrationNativeMldsa.Source) :=
  RegistrationNativePlatformSecretWordOrdinary.State source Platform × RegistrationNativeSecretWordInterpreter.State n KemSK

def core (before : State n KemSK Platform source) : RegistrationNativeSecretWordAtomServerCredit.State n KemSK source :=
  (before.1.1, before.2)

noncomputable def typed : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (State n KemSK Platform source) (OracleComp Combined)) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (RegistrationNativeSecretWordInterpreter.handler setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
      route sign input inside (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge))
      ((RegistrationNativePlatformSecretWordFrontend.handler (n := n) setup checks
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1)).run before.2

noncomputable def charged : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (State n KemSK Platform source × Nat) (OracleComp Combined)) := fun query before =>
  (fun result => (result.1, (result.2, before.2 + cost query (core source before.1)))) <$>
    (typed setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1

omit primitive in
private theorem map_apply {m : Type → Type} [Monad m] [LawfulMonad m] {S A B : Type}
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := bind_pure_comp _ _

theorem charged_erases (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : State n KemSK Platform source) (spent : Nat) :
    Prod.map id Prod.fst <$>
      (charged setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (before, spent) =
      (typed setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before := by
  simp only [charged, StateT.run, Functor.map_map, Prod.map, id_eq, Prod.mk.eta, id_map']

/-- The actual corrected-platform typed Build spends exactly the capability moved before AD hashing. -/
theorem build_credit (handle : Nat) (application : Option (Slice U8))
    (before : State n KemSK Platform source)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) × State n KemSK Platform source)
    (supported : result ∈ support ((typed setup checks wire source route sign input inside selected pairs publicKey challenge
      selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      (.inr (.build handle application))).run before)) :
    credit selectedAccept (core source result.2) + cost (.inr (.build handle application)) (core source before) =
      credit selectedAccept (core source before) := by
  dsimp only [typed, StateT.run, RegistrationNativePlatformSecretWordFrontend.handler,
    RegistrationNativePlatformSecretWordFrontend.build] at supported
  simp only [simulateQ_map, map_apply, Functor.map_map, ← QueryImpl.simulateQ_compose, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  have spent := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBuildCredit.body_credit
    setup.source view failure allocation erased helper sign writer reservePeer _ handle application before.1.1.server
    (before.1.1.environment.receipts, before.1.2) before.2 actual called
  dsimp only [core, credit, cost]
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.State' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.State

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.charged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.charged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.charged_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.charged_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.build_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.build_credit
