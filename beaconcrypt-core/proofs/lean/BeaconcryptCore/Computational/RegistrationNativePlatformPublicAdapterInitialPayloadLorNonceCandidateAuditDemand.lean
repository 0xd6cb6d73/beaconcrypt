-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordFrontendSource
import BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedTraceSource
import BeaconcryptCore.Computational.RegistrationNativeSecretWordProtection
/-! The current checked source’s actual Unit audits retain exactly the evaluated symbolic demand occurrences, including optional-input refusals. The actual corrected native and Word frontend callback trees have the same evaluated demand log and full frontend/platform result. The protected prefix and optional input are derived from the actual sampled seed and scalar in this source cut; no caller audit/source relation, AD value or successful-callback condition is supplied. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand
open RegistrationNativeSecretWordMessage (Message eval)
open RegistrationNativeSecretWordCheckedFrontend (Spec PlainSpec erase implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace (demandEvent demands)
variable {n : Nat} {KemSK A : Type}
private def nativeEventDemand : RegistrationNativeG2Trace.Event → Option RegistrationNativeRelatedFamily.Message
  | .demand message => some message
  | _ => none
def nativeDemands (before : RegistrationNativeG2Trace.State) : List RegistrationNativeRelatedFamily.Message :=
  before.events.filterMap nativeEventDemand
private theorem event_list_source (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (events : List RegistrationNativeSecretWordFrontendTrace.Event) :
    nativeDemands ⟨none, events.map (RegistrationNativeSecretWordCheckedTrace.event candidate)⟩ =
      (demands ⟨none, events⟩).map (eval candidate) := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    cases event <;> first | exact ih | exact congrArg (List.cons _) ih

theorem state_source (candidate : PqxdhKemIndCca.MlKemSharedSecret) (before : RegistrationNativeSecretWordFrontendTrace.State) :
    nativeDemands (RegistrationNativeSecretWordCheckedTrace.state candidate before) = (demands before).map (eval candidate) :=
  event_list_source candidate before.events
/-- The actual checked Unit audits retain the same evaluated demand occurrences of every adaptive Word program. -/
theorem word_program (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (inside : RegistrationNativeSuffixKeyPrf.Prefix → Bool) (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (input : Message → Option RegistrationNativeSecretWord.Key)
    (work : OracleComp (RegistrationNativeSecretWordInterface.Spec n KemSK) A)
    (before : RegistrationNativeSecretWordFrontendTrace.State) :
    Prod.map id (List.map (eval candidate)) <$>
      simulateQ (erase ∘ₛ implementation source inside candidate input)
        ((simulateQ (traceImpl demandEvent) work).run (demands before)) =
      Prod.map id nativeDemands <$>
        (simulateQ (RegistrationNativeSecretWordCheckedTrace.handler candidate)
          (simulateQ (implementation source inside candidate input) work)).run
            (RegistrationNativeSecretWordCheckedTrace.state candidate before) := by
  have projected := congrArg (simulateQ (erase ∘ₛ implementation source inside candidate input))
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateDemandTrace.program_source work before)
  simp only [simulateQ_map] at projected
  have evaluated := congrArg (Functor.map (Prod.map id (List.map (eval candidate)))) projected
  have traced := RegistrationNativeSecretWordCheckedTraceSource.word_program source inside candidate input work before
  have observed := congrArg (Functor.map (Prod.map id nativeDemands)) traced
  simp only [Functor.map_map, Prod.map_def, id_eq, state_source] at evaluated observed
  exact evaluated.symm.trans observed

section Frontend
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
noncomputable def wordTrace (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform) :
    OracleComp (PlainSpec n KemSK)
      ((RegistrationNativeRawAdapter.TypedSpec.Range query × RegistrationNativePlatformSecretWordOrdinary.State source Platform) × List Message) :=
  simulateQ (erase ∘ₛ implementation setup.source protected candidate formedInput)
    ((simulateQ (traceImpl demandEvent) ((wordController query).run before)).run [])
noncomputable def nativeTrace (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform) :
    OracleComp (PlainSpec n KemSK)
      ((RegistrationNativeRawAdapter.TypedSpec.Range query × RegistrationNativePlatformPublicFrontend.State source Platform) × RegistrationNativeG2Trace.State) :=
  (simulateQ (RegistrationNativeSecretWordCheckedTrace.handler candidate)
    (simulateQ (RegistrationNativeSecretWordCheckedFrontend.native setup.source protected candidate formedInput)
      (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed
        ((nativeController query).run (RegistrationNativePlatformSecretWordOrdinary.evaluate candidate before))))).run
    RegistrationNativeG2Trace.initial
/-- The literal current native callback and its checked audit demands retain the evaluated symbolic occurrence log and full source state. -/
theorem frontend_query (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform) :
    Prod.map (Prod.map id (RegistrationNativePlatformSecretWordOrdinary.evaluate candidate)) (List.map (eval candidate)) <$>
      wordTrace (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer candidate seed scalar query before =
    Prod.map id nativeDemands <$>
      nativeTrace (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer candidate seed scalar query before := by
  have actual := congrArg (fun program => Prod.map id nativeDemands <$>
      (simulateQ (RegistrationNativeSecretWordCheckedTrace.handler candidate) program).run RegistrationNativeG2Trace.initial)
    (RegistrationNativePlatformSecretWordFrontendSource.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer protected candidate seed scalar query before)
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] at actual
  have words := word_program setup.source protected candidate formedInput ((wordController query).run before)
    RegistrationNativeSecretWordFrontendTrace.initial
  have lifted := congrArg (Functor.map (Prod.map (Prod.map id (RegistrationNativePlatformSecretWordOrdinary.evaluate candidate)) id)) words
  simp only [Functor.map_map, Prod.map_def, id_eq, RegistrationNativeSecretWordCheckedTrace.state,
    RegistrationNativeSecretWordFrontendTrace.initial, demands, List.filterMap_nil, Option.map_none, List.map_nil] at lifted
  simp only [RegistrationNativeG2Trace.initial] at actual
  simpa only [wordTrace, nativeTrace, Prod.map_def, id_eq, RegistrationNativeG2Trace.initial] using lifted.trans actual.symm
end Frontend

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand.nativeDemands' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand.nativeDemands

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand.state_source' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand.state_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand.word_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand.word_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand.wordTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand.wordTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand.nativeTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand.nativeTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand.frontend_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditDemand.frontend_query
