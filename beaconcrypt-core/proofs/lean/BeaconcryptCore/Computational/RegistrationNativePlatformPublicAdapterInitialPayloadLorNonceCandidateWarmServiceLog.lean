-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace

/-! Executable logging of the actual SDK service request retains the demanded descriptor through the current five-leaf warm source theorem. Instantiating this logger at the actual Build program retains the service-request position after literal token take and transcript AD hashing. All reached source states and failures remain literal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (Source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}



open BeaconcryptCore.Refinement
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice)
variable {P E : Type} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)





open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State Source embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer (NativeState)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries (ActualState project target controller)

variable (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool) (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (placeholder : ratchet.RatchetMaterial)

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativeRelatedFamily (Message)

def serviceEvent : (query : RegistrationNativePlatformServerFrontendProgram.Spec.Domain) →
    RegistrationNativePlatformServerFrontendProgram.Spec.Range query → Option Message
  | .service _ _ message, _ => some message
  | _, _ => none

def requestLog {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X) :
    OracleComp RegistrationNativePlatformServerFrontendProgram.Spec (X × List Message) :=
  (simulateQ (traceImpl serviceEvent) work).run []

omit primitive in
private theorem trace_erases {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X) (log : List Message) :
    Prod.fst <$> (simulateQ (traceImpl serviceEvent) work).run log = work := by
  induction work using OracleComp.inductionOn generalizing log with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    simp only [traceImpl, StateT.run, map_bind, bind_assoc, pure_bind]
    apply bind_congr
    intro reply
    exact ih reply _

omit primitive in
/-- The SDK logger preserves the literal actual query tree. -/
theorem requestLog_erases {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X) :
    Prod.fst <$> requestLog work = work := trace_erases work []

/-- The actual five-leaf warm source preserves the same-run service-request descriptors and all source/platform poststates. -/
theorem program_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) {X : Type}
    (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (localState : PublicState P × Bool) (before : State n KemSK ProviderState) :
    Prod.map id project <$>
      (simulateQ (target (n := n) setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
        selectedSlot knownKeys placeholder) (requestLog work)).run (localState,embed (table selectedSlot key knownKeys nonces) before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target (n := n) setup codec route wire sign seed scalar candidate provider
        keyView failure allocation erased helper writer reserve) (requestLog work)).run (project (localState,embed (table selectedSlot key knownKeys nonces) before)) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram.program_source setup codec route wire sign seed scalar candidate provider key
    keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder converted length nonces (requestLog work) localState before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog.serviceEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog.serviceEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog.requestLog' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog.requestLog

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog.requestLog_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog.requestLog_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog.program_source
