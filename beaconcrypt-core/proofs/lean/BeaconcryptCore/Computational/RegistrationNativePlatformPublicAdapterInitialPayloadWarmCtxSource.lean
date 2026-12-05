-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource
/-! The literal complete current initial client has a full warm source execution with every private challenged-slot, monitor, parser/ledger and frontend result retained. The concrete eager source dictionary retains operational component history, actual native/opaque backend, World and cache. This operational transport does not bound its genuine nonce event or claim ideal bit independence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open RegistrationNativeHiddenInterpreter (Provider)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (materials : Slot n → PqxdhDeploymentHiddenLayout.Material) (key : CtxRomAuth.CtxKey) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (monitor : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)

noncomputable def sourceProgram (tracker : Tracker n) (initialComponent : AdaptiveCtxDynamicKnownKeys.SourceState) :=
  (simulateQ
    (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key)
    (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign
        selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer selectedSlot knownKeys placeholder)
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile setup.source.crypto wire serverKeyId bounds
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work monitor)) frontBefore)).run
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.embed materials ((closeBefore, tracker), initialComponent))

/-- The actual constructed key-free initial client compiles to the full eager warm source dictionary while retaining every monitor/application result, original parser/ledger state, frontend, opaque backend, operational history and total private selected-slot receipt. No supplied source-run equality, nonce freshness or successful-challenge premise is used. -/
theorem client_source (tracker : Tracker n) (initialComponent : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (result.1.1,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.embed materials (result.1.2, result.2))) <$>
      (simulateQ
        (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
          RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar candidate provider (fun slot => (materials slot).2)
          selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor frontBefore closeBefore tracker)).run initialComponent =
      sourceProgram setup checks codec route wire source sign seed scalar candidate provider materials key
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor frontBefore closeBefore tracker initialComponent := by
  exact RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.literal_source
    setup codec route wire sign seed scalar candidate provider materials key
    (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign
        selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer selectedSlot knownKeys placeholder)
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile setup.source.crypto wire serverKeyId bounds
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work monitor)) frontBefore) ((closeBefore, tracker), initialComponent)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.client_source
