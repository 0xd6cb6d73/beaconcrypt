-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure
/-! The genuine original nonce flag is bounded by repeated actual Server demands through two marginals of the same actual metadata-preserving execution. No caller event or whole-run correspondence is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBadMass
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

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish (project cleanLocal)

variable (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (placeholder : ratchet.RatchetMaterial)

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl Traces)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (Event frontEvent isBuild)
private abbrev Block (n : Nat) := RegistrationNativeRawAdapter.TypedSpec.Domain × List (Event n)
local notation "controller" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign
  selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
local notation "actual" => RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key





open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger (trackedLogged)
variable (nonces : Slot n → CtxNonce)
local notation "closure" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler
  setup codec route wire sign seed scalar candidate provider nonces
local notation "compiled" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.compiled (n := n)
  setup wire sign scalar checks mldsa selectedOwner selectedAccept keyView failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
local notation "witness" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.run
  setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces
local notation "unfiltered" => RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
  RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key

local notation "materials" => table selectedSlot key knownKeys nonces
local notation "inputOf" => RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar
local notation "insideOf" => RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))
local notation "original" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.originalRun
  setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces
local notation "warm" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked
  setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept (setup.dh.publicKey scalar) keyView failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences (DemandRepeated serverDemands)

/-- The genuine original nonce-event probability is bounded by repeated actual Server demands on the same source, retaining actual callback metadata. Initial-state facts are discharged by startup constructors at the endpoint. -/
theorem bad_le_repeated (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State)
    (initialKeys : RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.Slots inputOf insideOf candidate closeBefore.1.keys [])
    (clear : state.2 = false) (fresh : state.1.selected.1.usedNonces = []) :
    Pr{let result ← original work frontBefore closeBefore tracker state}[result.2.2 = true] ≤
    Pr{let result ← (simulateQ warm
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)).run
        ((frontBefore,embed materials (closeBefore,state.1)),[])}[
      DemandRepeated inputOf insideOf candidate (serverDemands result.2.2)] := by
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.original_source
    setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state,
    ← RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.source
    setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state,
    prEvent_map, prEvent_map]
  apply prEvent_mono_of_support
  exact fun result supported bad => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.bad_repeated
    setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state
    initialKeys clear fresh result supported bad

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBadMass

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBadMass.bad_le_repeated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBadMass.bad_le_repeated
