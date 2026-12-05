-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences
/-! The actual early-KEM private interpreter of the raw callback block client is exactly the source-owned occurrence logger after dropping its stored charge field. This state projection retains every actual typed tag, demand sublog and complete frontend/platform/private poststate. The whole cold adaptive raw client therefore inherits the at-most-one Server atom-demand bound and the distinct-position not-both-atom result, including all failures before installation. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks (WordBlock)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences (Block)

def dropCharge (blocks : List Block) : List WordBlock := blocks.map (fun block => (block.tag, block.entries))
def serverLog {T : Type} (blocks : List (RegistrationNativeRawAdapter.TypedSpec.Domain × List T)) : List T :=
  (blocks.map (fun block => match block.1 with | .inr (.build _ _) => block.2 | _ => [])).flatten

theorem serverLog_dropCharge (blocks : List Block) :
    serverLog (dropCharge blocks) = RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.serverLog blocks := by
  simp only [serverLog, dropCharge, List.map_map,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.serverLog]
  rfl

private theorem map_apply {m : Type → Type} [Monad m] [LawfulMonad m] {S X Y : Type}
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = (fun result => (observe result.1, result.2)) <$> work before := bind_pure_comp _ _

open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWord (Key)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativeSecretWordAtomServerCredit (credit cost)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit (State core typed charged)
variable {n : Nat} {KemSK A I Platform E : Type} {base : OracleSpec I}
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


local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "provider" => RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
local notation "controller" => RegistrationNativePlatformSecretWordFrontend.handler (n := n) setup checks canonical source sign
  selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
local notation "native" => RegistrationNativeSecretWordInterpreter.handler setup canonical route sign input inside provider
local notation "runTyped" => typed setup checks wire source route sign input inside selected pairs publicKey challenge
  selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer


def project (before : State n KemSK Platform source × List Block) :
    (RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) × RegistrationNativeSecretWordInterpreter.State n KemSK :=
  ((before.1.1, dropCharge before.2), before.1.2)
noncomputable def actual : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT ((RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) ×
      RegistrationNativeSecretWordInterpreter.State n KemSK) (OracleComp Combined)) :=
  ((native).mapStateTBase (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.rawBlocks (n := n)
    setup checks canonical source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)).flattenStateT
/-- Dropping stored charges preserves the literal actual private interpretation and every callback demand block. -/
theorem query_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : State n KemSK Platform source × List Block) :
    Prod.map id (project source) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.handler setup checks wire source route sign input inside selected pairs publicKey challenge
        selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
      (actual setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (project source before) := by
  unfold actual
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp only [
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.handler,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.rawBlocks,
    project, dropCharge, StateT.run, simulateQ_map, map_apply, Functor.map_map,
    Prod.map_def, id_eq, List.map_append, List.map_cons, List.map_nil]

/-- The same actual private interpretation and callback metadata projection compose through every adaptive program. -/
theorem program_source (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (before : State n KemSK Platform source × List Block) :
    Prod.map id (project source) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.handler setup checks wire source route sign input inside selected pairs publicKey challenge
        selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run before =
      (simulateQ (actual setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run (project source before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ (project source)
    (query_source setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work before
/-- The actual raw callback client inherits at most one Server atom demand from the source-owned credit proof. -/
theorem initialized (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (before : State n KemSK Platform source)
    (sessions : before.1.1.server.sessions = []) (parsed : before.1.1.parsedAccepts = 0)
    (result : A × ((RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) ×
      RegistrationNativeSecretWordInterpreter.State n KemSK))
    (supported : result ∈ support ((simulateQ (actual setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run ((before.1, []), before.2))) :
    (serverLog result.2.1.2).countP (fun message => decide (message.kem = RegistrationNativeSecretWord.Word.atom)) ≤ 1 := by
  have same := program_source setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer work (before, [])
  have opened : result ∈ support (Prod.map id (project source) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.handler setup checks wire source route sign input inside selected pairs publicKey challenge
        selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run (before, [])) := by
    rw [same]
    simpa only [project, dropCharge, List.map_nil] using supported
  rw [support_map] at opened
  obtain ⟨observed, reached, equal⟩ := opened
  cases equal
  have bounded := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.initialized
    setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer work before sessions parsed observed reached
  simpa only [Prod.map_def, id_eq, project, serverLog_dropCharge] using bounded
/-- Two distinct actual raw Server-demand positions cannot both carry the opaque selected atom. -/
theorem not_both (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (before : State n KemSK Platform source)
    (sessions : before.1.1.server.sessions = []) (parsed : before.1.1.parsedAccepts = 0)
    (result : A × ((RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) ×
      RegistrationNativeSecretWordInterpreter.State n KemSK))
    (supported : result ∈ support ((simulateQ (actual setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run ((before.1, []), before.2)))
    (earlier middle later : List Message) (first second : Message)
    (shape : serverLog result.2.1.2 = earlier ++ [first] ++ middle ++ [second] ++ later) :
    ¬ (first.kem = RegistrationNativeSecretWord.Word.atom ∧ second.kem = RegistrationNativeSecretWord.Word.atom) := by
  have bounded := initialized setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer work before sessions parsed result supported
  rintro ⟨one, two⟩
  simp only [shape, List.countP_append, List.countP_singleton, one, two, decide_true, ite_true] at bounded
  omega
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.dropCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.dropCharge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.serverLog' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.serverLog

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.serverLog_dropCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.serverLog_dropCharge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.not_both' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.not_both
