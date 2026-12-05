-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand
/-! Executable native and Word callback dictionaries retain each actual typed tag and that callback’s ordered demand sublog. The exact current checked-audit source equality transports the full adaptive program with its complete frontend/platform poststate and all failures, after evaluating symbolic descriptors. Callback association is carried by the computation itself; it is not reconstructed from an existential tag or supplied as a caller relation. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks
open RegistrationNativeSecretWordMessage (Message eval)
open RegistrationNativeSecretWordCheckedFrontend (Spec PlainSpec erase implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand (wordTrace nativeTrace nativeDemands frontend_query)
variable {n : Nat} {KemSK A : Type}
abbrev WordBlock := RegistrationNativeRawAdapter.TypedSpec.Domain × List Message
abbrev NativeBlock := RegistrationNativeRawAdapter.TypedSpec.Domain × List RegistrationNativeRelatedFamily.Message

def evaluate (candidate : PqxdhKemIndCca.MlKemSharedSecret) {source : RegistrationNativeMldsa.Source} {Platform : Type}
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) :
    RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock :=
  (RegistrationNativePlatformSecretWordOrdinary.evaluate candidate before.1,
    before.2.map (fun block => (block.1, block.2.map (eval candidate))))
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
variable (candidate : PqxdhKemIndCca.MlKemSharedSecret) (seed : PqxdhJointIdentity.IdentitySeed)
    (scalar : PqxdhJointGapDh.ScalarBytes)
local notation "protected" => RegistrationNativeSecretWordProtection.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))
local notation "formedInput" => RegistrationNativeSecretWordMessage.input setup.joint setup.dh seed scalar
local notation "wordController" => RegistrationNativePlatformSecretWordFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
local notation "nativeController" => RegistrationNativePlatformPublicFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

private noncomputable def nativeCallback (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicFrontend.State source Platform) :
    OracleComp (PlainSpec n KemSK)
      ((RegistrationNativeRawAdapter.TypedSpec.Range query × RegistrationNativePlatformPublicFrontend.State source Platform) × RegistrationNativeG2Trace.State) :=
  (simulateQ (RegistrationNativeSecretWordCheckedTrace.handler candidate)
    (simulateQ (RegistrationNativeSecretWordCheckedFrontend.native setup.source protected candidate formedInput)
      (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((nativeController query).run before)))).run
    RegistrationNativeG2Trace.initial

noncomputable def wordBlocks : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) (OracleComp (PlainSpec n KemSK))) :=
  fun query before => (fun traced => (traced.1.1, (traced.1.2, before.2 ++ [(query, traced.2)]))) <$>
    wordTrace setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer candidate seed scalar query before.1
noncomputable def nativeBlocks : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock) (OracleComp (PlainSpec n KemSK))) :=
  fun query before => (fun traced => (traced.1.1, (traced.1.2, before.2 ++ [(query, nativeDemands traced.2)]))) <$>
    nativeCallback setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer candidate seed scalar query before.1

/-- One actual typed callback keeps its own tag and exact demand sublog through the current checked source correspondence. -/
theorem query_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) :
    Prod.map id (evaluate candidate) <$>
      (wordBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer candidate seed scalar query).run before =
      (nativeBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer candidate seed scalar query).run (evaluate candidate before) := by
  have actual := frontend_query (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer candidate seed scalar query before.1
  have mapped := congrArg (Functor.map (fun traced => (traced.1.1, (traced.1.2,
    (evaluate candidate before).2 ++ [(query, traced.2)])))) actual
  simpa only [wordBlocks, nativeBlocks, nativeCallback, nativeTrace, evaluate, StateT.run, Functor.map_map,
    Prod.map_def, id_eq, List.map_append, List.map_cons, List.map_nil] using mapped

/-- Every adaptive current callback sequence retains its actual tags, demand sublogs and full native state. -/
theorem program_source (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock) :
    Prod.map id (evaluate candidate) <$>
      (simulateQ (wordBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer candidate seed scalar) work).run before =
      (simulateQ (nativeBlocks (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer candidate seed scalar) work).run (evaluate candidate before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ (evaluate candidate)
    (query_source setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer candidate seed scalar) work before
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.WordBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.WordBlock

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.NativeBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.NativeBlock

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.evaluate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.wordBlocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.wordBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.nativeBlocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.nativeBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.program_source
