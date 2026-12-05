-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordAliasClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordAliasSource
/-! Exact recovery guess preservation for the actual candidate-free callback metadata extension. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWordCheckedFrontend (erase implementation native)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativeSecretWordCheckedClosure (drop plain)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks (WordBlock NativeBlock evaluate)
variable {n : Nat} {KemSK A : Type}
open PqxdhServerAuthExperiment (Setup Checks)
variable {I Platform E : Type} {base : OracleSpec I}
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))



variable (route : RawCtxServerRouting.SenderDecoder) (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) A)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform)
    (ordinary : RegistrationNativePublicInterpreter.State n KemSK) (kem : RegistrationNativeSecretWordKemProvider.State KemSK)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "target" => setup.joint.staticDh seed (setup.dh.publicKey scalar)
local notation "protected" => RegistrationNativeSecretWordProtection.inside target
local notation "formedInput" => RegistrationNativeSecretWordMessage.input setup.joint setup.dh seed scalar
local notation "early" => RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selectedOwner pairs publicKey challenge
local notation "initial" => RegistrationNativeSecretWordInterpreter.initial ordinary kem
local notation "compiled" => RegistrationNativeFullCompiler.compile setup.source.crypto canonical serverKeyId bounds mode work
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource (wordTree wordRun WordResult)
omit primitive in
private theorem guesses_map {X Y : Type} (f : X → Y) (tree : OracleComp Combined X) :
    RegistrationNativeSecretWordRecoveryCompiler.guesses (f <$> tree) =
      RegistrationNativeSecretWordRecoveryCompiler.guesses tree := by
  simp only [RegistrationNativeSecretWordRecoveryCompiler.guesses, RegistrationNativeSecretWordRecoveryCompiler.run,
    simulateQ_map, StateT.run_map, Functor.map_map]

theorem tree_erases :
    Prod.map id Prod.fst <$> wordTree (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer serverKeyId bounds mode work before =
    RegistrationNativePlatformSecretWordFrontend.run (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer serverKeyId bounds mode work before := by
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.program_erases
    setup checks canonical source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer compiled (before, [])

local notation "bare" => RegistrationNativePlatformSecretWordFrontend.run (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer serverKeyId bounds mode work before
local notation "interpreted" => RegistrationNativeSecretWordInterpreter.handler setup canonical route sign formedInput protected early

theorem run_erases :
    Prod.map (Prod.map id Prod.fst) id <$>
      wordRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge =
    (simulateQ interpreted bare).run initial := by
  have equality := congrArg (fun tree => (simulateQ interpreted tree).run initial)
    (tree_erases (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      serverKeyId bounds mode work before)
  simpa only [simulateQ_map, StateT.run_map, wordRun, Prod.map_def, id_eq] using equality

local notation "aliasClient" => RegistrationNativePlatformSecretWordAliasClient.client (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer route formedInput protected early
  serverKeyId bounds mode work before ordinary kem

theorem alias_erases :
    Prod.map Prod.fst id <$> aliasClient = (simulateQ interpreted bare).run initial := by
  have equality := congrArg (fun tree => (simulateQ interpreted tree).run initial)
    (RegistrationNativeSecretWordFrontendTrace.program_erase bare RegistrationNativeSecretWordFrontendTrace.initial)
  simpa only [RegistrationNativePlatformSecretWordAliasClient.client, RegistrationNativeSecretWordInterpreter.execute,
    RegistrationNativeSecretWordFrontendTrace.program, simulateQ_map, StateT.run_map, Prod.map_def, id_eq] using equality

/-- The actual callback metadata extension has exactly the original recovery guess program. -/
theorem guesses_source :
    RegistrationNativeSecretWordRecoveryCompiler.guesses
      (wordRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge) =
    RegistrationNativeSecretWordRecoveryCompiler.guesses aliasClient := by
  calc
    _ = RegistrationNativeSecretWordRecoveryCompiler.guesses (Prod.map (Prod.map id Prod.fst) id <$>
      wordRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge) := (guesses_map _ _).symm
    _ = RegistrationNativeSecretWordRecoveryCompiler.guesses (Prod.map Prod.fst id <$> aliasClient) :=
      congrArg RegistrationNativeSecretWordRecoveryCompiler.guesses
        ((run_erases setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge).trans
          (alias_erases setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge).symm)
    _ = _ := guesses_map _ _

/-- The complete metadata client inherits both original combined recovery bills from the source budget. -/
theorem run_bound (budget : PqxdhDeploymentInterface.Budget) (bounded : RegistrationNativeInterface.Respects budget work)
    (kind : RegistrationNativeSecretWordServiceCaps.Kind) :
    (wordRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge).IsQueryBoundP
      (RegistrationNativeSecretWordServiceCaps.Counted kind) (budget.cap 4 + budget.cap 5) := by
  have same := (run_erases setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge).trans
    (alias_erases setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge).symm
  have transferred := congrArg (fun tree => tree.IsQueryBoundP (RegistrationNativeSecretWordServiceCaps.Counted kind) (budget.cap 4 + budget.cap 5)) same
  simp only [isQueryBoundP_map_iff] at transferred
  exact transferred.mpr (RegistrationNativePlatformSecretWordAliasClient.client_bound setup checks wire source sign selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer route formedInput protected early
    serverKeyId bounds mode work before ordinary kem budget bounded kind)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure.tree_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure.tree_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure.run_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure.run_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure.alias_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure.alias_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure.guesses_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure.guesses_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure.run_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure.run_bound
