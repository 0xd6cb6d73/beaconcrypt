-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordLiveSource
/-! Preparation safety is invariant under a pure output map because supported query prefixes are unchanged. The executable callback block logger projects to the literal original Word source tree, so the existing current-source live-safety proof internally supplies preparation for its whole raw execution. From the existing empty-roster initialization, checked and original private interpretations therefore agree with all callback metadata and complete source/private poststates retained; no preparation certificate is imposed on the caller. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWord (Key)
open RegistrationNativeSecretWordInterface (Spec)
open RegistrationNativeSecretWordInterpreter (State M)
open RegistrationNativeSecretWordInterpreterChecked (AllPrepared Prefix Prepared)
variable {n : Nat} {KemSK A B : Type}
private theorem pure_prepared (input : Message → Option Key) (implementation : QueryImpl (Spec n KemSK) (M n KemSK))
    (value : A) (before : State n KemSK) : AllPrepared input implementation (pure value) before := by
  intro query next after path
  have quiet := RegistrationNativeSecretWordLivePrefix.residual_queries implementation (fun _ => False)
    (pure value) _ before after path (allQueriesSatisfy_pure _ _)
  exact (((allQueriesSatisfy_query_bind_iff _ _ _).mp quiet).1).elim

/-- Pure output metadata cannot introduce an unprepared service prefix. -/
theorem prepared_map (input : Message → Option Key) (implementation : QueryImpl (Spec n KemSK) (M n KemSK))
    (work : OracleComp (Spec n KemSK) A) (change : A → B) (before : State n KemSK)
    (safe : AllPrepared input implementation work before) :
    AllPrepared input implementation (change <$> work) before := by
  rw [map_eq_bind_pure_comp]
  exact RegistrationNativeSecretWordLivePrefix.bind input implementation work _ before safe
    (fun result _ => pure_prepared input implementation _ result.2)
/-- Erasing only final output metadata also reflects every actual preparation prefix. -/
theorem prepared_of_map (input : Message → Option Key) (implementation : QueryImpl (Spec n KemSK) (M n KemSK))
    (work : OracleComp (Spec n KemSK) A) (change : A → B) (before : State n KemSK)
    (safe : AllPrepared input implementation (change <$> work) before) :
    AllPrepared input implementation work before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => exact pure_prepared input implementation value before
  | query_bind query next ih =>
    simp only [map_bind] at safe
    apply RegistrationNativeSecretWordLivePrefix.query input implementation query next before
    · exact safe query (fun reply => change <$> next reply) before (.refl _ _)
    · intro reached supported
      apply ih reached.1 reached.2
      intro later tail after path
      exact safe later tail after (.step query (fun reply => change <$> next reply) before reached.1 reached.2 _ after supported path)

section Source
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeSecretWordInterpreter (Provider)
open RegistrationNativeSecretWordInterpreterChecked (handlerChecked)
variable {I Platform E : Type} {base : OracleSpec I}
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (input : Message → Option Key) (inside : RegistrationNativeSuffixKeyPrf.Prefix → Bool) (provider : Provider KemSK)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) A)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform) (empty : before.1.server.sessions = [])
    (ordinary : RegistrationNativePublicInterpreter.State n KemSK) (kem : RegistrationNativeSecretWordKemProvider.State KemSK)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "unlogged" => RegistrationNativePlatformSecretWordFrontend.run (n := n) setup checks wire source sign
  selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
  serverKeyId bounds mode work before
local notation "initial" => RegistrationNativeSecretWordInterpreter.initial ordinary kem

local notation "loggedSource" =>
  StateT.run (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.rawBlocks (n := n)
    setup checks canonical source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
    (RegistrationNativeFullCompiler.compile setup.source.crypto canonical serverKeyId bounds mode work)) (before, [])
include empty
/-- Preparation of the actual logged source follows internally from its literal AST erasure and the current live source proof. -/
theorem source_prepared :
    AllPrepared input (handlerChecked setup canonical route sign input inside provider) loggedSource initial := by
  apply prepared_of_map input (handlerChecked setup canonical route sign input inside provider) loggedSource (Prod.map id Prod.fst) initial
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.program_erases]
  simpa only [RegistrationNativePlatformSecretWordFrontend.run] using
    RegistrationNativePlatformSecretWordLiveSafety.run setup wire route sign input inside provider checks source selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer serverKeyId bounds mode work before empty ordinary kem
/-- The actual logged source has exactly the checked and original private interpretations, with preparation discharged internally. -/
theorem source_checked :
    (simulateQ (handlerChecked setup canonical route sign input inside provider) loggedSource).run initial =
      (simulateQ (RegistrationNativeSecretWordInterpreter.handler setup canonical route sign input inside provider) loggedSource).run initial :=
  RegistrationNativeSecretWordInterpreterChecked.program_source setup canonical route sign input inside provider _ _
    (source_prepared setup checks wire source route sign input inside provider selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer serverKeyId bounds mode work before empty ordinary kem)
end Source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap.prepared_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap.prepared_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap.prepared_of_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap.prepared_of_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap.source_prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap.source_prepared

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap.source_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap.source_checked
