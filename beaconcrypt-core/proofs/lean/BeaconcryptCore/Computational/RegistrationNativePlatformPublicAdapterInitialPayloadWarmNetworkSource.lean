-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmClientSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMarkedSource
/-! The actual initial CTX compiler and the native warm source have the same named network observation. The executable observer excludes the legitimate Finish application list, old secrecy ledger and all native/backend journals. This operational equality does not prove ideal bit independence or any cryptographic distance. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource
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

/-- Network observation uses only the original public publication, answer, selected public target and network transcript. -/
def networkValue (publication : RegistrationNativeExperiment.Public)
    (result : (A × RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor) × RegistrationNativeLedger.State) :
    RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.PublicResult A :=
  RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.publicResult (publication,result.1)

/-- The same entire initial client has identical actual network decisions under the key-free CTX source compiler and the native warm source dictionary. -/
theorem network_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (tracker : Tracker n) (initialComponent : AdaptiveCtxDynamicKnownKeys.SourceState)
    (publication : RegistrationNativeExperiment.Public)
    (event : RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.PublicResult A → Bool) :
    (fun result => event (networkValue publication result.1.1.1)) <$>
      (simulateQ
        (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
          RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar candidate provider nonces
          selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor frontBefore closeBefore tracker)).run initialComponent =
      (fun result => event (networkValue publication result.1)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider key
          checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
          (RegistrationNativeFullCompiler.compile setup.source.crypto wire serverKeyId bounds .P
            (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor))).run
              (project (frontBefore,embed (table selectedSlot key knownKeys nonces) (closeBefore,initialComponent))) := by
  have complete := RegistrationNativePlatformPublicAdapterInitialPayloadWarmClientSource.client_source setup checks codec route wire source sign seed scalar candidate provider nonces key
    selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
    serverKeyId bounds bit work monitor frontBefore closeBefore converted length tracker initialComponent
  have observed := congrArg (Functor.map (fun result => event (networkValue publication result))) complete
  simpa only [Functor.map_map] using observed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.network_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.network_source
