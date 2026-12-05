-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace
import BeaconcryptCore.Computational.RegistrationNativeSecretWordAliasServiceHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordAliasSource
/-! Actual per-callback literal demands retain their own recovery receipt in the complete current Word client. A chronological observer is added and erased internally; no caller trace, success or prepared-prefix law is supplied. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRecoveryLog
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
local notation "interpreted" => RegistrationNativeSecretWordInterpreter.handler setup canonical route sign formedInput protected early
local notation "tree" => wordTree (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
  serverKeyId bounds mode work before
local notation "actual" => wordRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
  route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge

noncomputable def tracedRun :=
  (simulateQ interpreted (RegistrationNativeSecretWordFrontendTrace.program tree)).run initial

/-- Adding the chronological observer changes no actual source query or reached private state. -/
theorem trace_erases :
    Prod.map Prod.fst id <$>
      tracedRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge = actual := by
  have equality := congrArg (fun ast => (simulateQ interpreted ast).run initial)
    (RegistrationNativeSecretWordFrontendTrace.program_erase tree RegistrationNativeSecretWordFrontendTrace.initial)
  simpa only [tracedRun, RegistrationNativeSecretWordFrontendTrace.program, simulateQ_map, StateT.run_map,
    Prod.map_def, id_eq, wordRun] using equality

local notation "traced" => tracedRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
  route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge

/-- Erasing the extra observer retains the exact same complete literal recovery log. -/
theorem logged_source (candidate : RegistrationNativeSuffixKeyPrf.Secret) :
    Prod.map (Prod.map Prod.fst id) id <$>
      RegistrationNativeSecretWordRecoveryBound.logged setup.source candidate traced =
      RegistrationNativeSecretWordRecoveryBound.logged setup.source candidate actual := by
  have equality := congrArg (RegistrationNativeSecretWordRecoveryBound.logged setup.source candidate)
    (trace_erases setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge)
  simpa only [RegistrationNativeSecretWordRecoveryBound.logged, simulateQ_map, StateT.run_map,
    Prod.map_def, id_eq] using equality

/-- Every actual callback demand of a protected literal carries its own concrete recovery receipt, including failed Builds. -/
theorem demand_logged (empty : before.1.server.sessions = []) (candidate : RegistrationNativeSuffixKeyPrf.Secret)
    (result : (WordResult source A Platform × RegistrationNativeSecretWordInterpreter.State n KemSK) × RegistrationNativeSecretWordRecoveryCompiler.State)
    (supported : result ∈ support (RegistrationNativeSecretWordRecoveryBound.logged setup.source candidate actual))
    (message : Message) (key : RegistrationNativeSecretWord.Key)
    (member : message ∈ RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace.blockLog result.1.1.2.2)
    (realized : formedInput message = some key) (protectedInput : protected key.head = true)
    (literal : key.word = .literal candidate) : candidate ∈ result.2.2 := by
  rw [← logged_source setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate, support_map] at supported
  obtain ⟨observed, possible, equal⟩ := supported
  cases equal
  have prepared := RegistrationNativeSecretWordPreparedTransfer.program setup canonical route sign formedInput protected early tree initial
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap.source_prepared
      setup checks wire source route sign formedInput protected early selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer serverKeyId bounds mode work before empty ordinary kem)
  have receipt := RegistrationNativeSecretWordAliasServiceHistory.program setup canonical route sign formedInput protected early candidate tree
    initial RegistrationNativeSecretWordFrontendTrace.initial (∅, [])
    (by intro descriptor formed impossible; cases impossible) prepared observed possible
  have interpretedSupport : observed.1 ∈ support traced := by
    apply OracleComp.support_simulateQ_run'_subset
      (RawCtxSelectedQueryTrace.recorded (RegistrationNativeSecretWordRecoveryCompiler.closed setup.source candidate)
        RegistrationNativeSecretWordRecoveryCompiler.literals) _ (∅, [])
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst possible
  have traceSupport : observed.1.1 ∈ support (RegistrationNativeSecretWordFrontendTrace.program tree) := by
    apply OracleComp.support_simulateQ_run'_subset interpreted _ initial
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst interpretedSupport
  have same := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace.same_demands (n := n)
    setup checks canonical source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    compiled before observed.1.1 traceSupport
  have demanded : RegistrationNativeSecretWordFrontendTrace.Event.demand message ∈ observed.1.1.2.events :=
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.mem_demands message observed.1.1.2).mp
      (by rw [← same]; exact member)
  exact receipt message key demanded realized protectedInput literal


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRecoveryLog
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRecoveryLog.tracedRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRecoveryLog.tracedRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRecoveryLog.trace_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRecoveryLog.trace_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRecoveryLog.logged_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRecoveryLog.logged_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRecoveryLog.demand_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRecoveryLog.demand_logged
