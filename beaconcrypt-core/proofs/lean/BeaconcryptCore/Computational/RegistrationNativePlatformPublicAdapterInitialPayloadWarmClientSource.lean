-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMarkedSource
/-! The complete executable initial CTX client has the exact full native warm source result after erasing its internal backend state and private tracker. Its result still contains the actual monitor, legitimate application observations and original parser/ledger outcome. This is source interpretation; source distribution, nonce/alias probabilities and ideal public fairness remain separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmClientSource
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
    (nonces : Slot n → CtxRomAuth.CtxNonce) (key : CtxRomAuth.CtxKey) (selectedOwner selectedAccept : Nat)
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

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish (project)

/-- The actual complete key-free CTX compiler returns the original full initial client result under the same native/eager source interpretation, without any supplied source-run relationship. -/
theorem client_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (tracker : Tracker n) (initialComponent : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => result.1.1.1) <$>
      (simulateQ
        (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
          RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar candidate provider nonces
          selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor frontBefore closeBefore tracker)).run initialComponent =
      Prod.fst <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider key
          checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
          (RegistrationNativeFullCompiler.compile setup.source.crypto wire serverKeyId bounds .P
            (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor))).run
              (project (frontBefore,embed (table selectedSlot key knownKeys nonces) (closeBefore,initialComponent))) := by
  have compiled := RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.client_source setup checks codec route wire source sign seed scalar candidate provider
    (table selectedSlot key knownKeys nonces) key selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor frontBefore closeBefore tracker initialComponent
  have projected := congrArg (Functor.map (fun result => result.1.1)) compiled
  have native := RegistrationNativePlatformPublicAdapterInitialPayloadWarmMarkedSource.initial_source setup codec route wire sign seed scalar candidate provider key
    checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    selectedSlot knownKeys placeholder converted length nonces serverKeyId bounds bit work monitor frontBefore (closeBefore,initialComponent) tracker
  have observed := congrArg (Functor.map Prod.fst) native
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.sourceProgram,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.embed,
    Functor.map_map] at projected observed
  exact projected.trans observed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmClientSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmClientSource.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmClientSource.client_source
