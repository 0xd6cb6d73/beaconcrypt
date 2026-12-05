-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient
/-! Private challenge markers and the original parser/monitor/ledger preserve the actual source Slice cap for selected submissions. This size certificate changes no client, event or source state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextClient
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open RegistrationNativeHiddenInterpreter (Provider)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase (Sized)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (selectedOwner selectedAccept : Nat)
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


private theorem typed :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.typedClient setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
      (RegistrationNativeFullCompiler.compile setup.source.crypto wire serverKeyId bounds .P
        (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor)) frontBefore closeBefore).AllQueriesSatisfy (Sized Usize.max) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFrontend.program setup codec route wire sign seed scalar candidate provider nonces
    checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    selectedSlot knownKeys placeholder _ frontBefore closeBefore

/-- Every actual selected sealing request of the full tracked adaptive client has a source-representable joined plaintext. -/
theorem compile (tracker : Tracker n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
      serverKeyId bounds bit work monitor frontBefore closeBefore tracker).AllQueriesSatisfy (Sized Usize.max) := by
  apply (isQueryBound_map_iff _ (Prod.map id Prod.fst) () _ _).mp
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.tracking_erases]
  exact typed setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor frontBefore closeBefore

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextClient.compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextClient.compile
