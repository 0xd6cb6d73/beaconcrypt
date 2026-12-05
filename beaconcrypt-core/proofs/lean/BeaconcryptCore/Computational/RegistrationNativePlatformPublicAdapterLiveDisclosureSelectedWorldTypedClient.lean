-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosureExecution
/-! The literal current stateful public frontend runs over the ongoing selected-material World. The frontend alone owns platform state, allocation and terminal frame reservation; the closed World uses only its internal Unit reservation. No callback is replaced by a static writer. This saved typed client accepts arbitrary adaptive typed work, including an unchanged full ledger compilation. Its exact physical-source transport and final eligible-event bounds remain separate obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypedClient
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
variable {n : Nat} {P E I KemSK ProviderState A : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]

noncomputable def client (setup : Setup base KemSK) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxRomAuth.CtxNonce)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (selectedOwner selectedAccept : Nat) (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.State n KemSK ProviderState) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec
      (Option (A × RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) ×
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.State n KemSK ProviderState) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.client setup wire sign seed scalar candidate provider nonces
    prior parent target nonce next route read
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign
      selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer selectedSlot knownKeys placeholder) work).run front) before

/-- The complete actual stateful frontend and all later adaptive callbacks cannot read the selected full76 table cell; the optional stopped result, complete frontend/World/backend state and primitive tree are identical. -/
theorem selected_cell (setup : Setup base KemSK) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxRomAuth.CtxNonce)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (replacement : FullOutput)
    (selectedOwner selectedAccept : Nat) (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.State n KemSK ProviderState) :
    client setup checks route read wire source sign seed scalar candidate provider nonces
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      selectedSlot knownKeys placeholder work front before =
    client setup checks route read wire source sign seed scalar candidate provider nonces prior parent target nonce next
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      selectedSlot knownKeys placeholder work front before := by
  unfold client
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.client]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypedClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypedClient.selected_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypedClient.selected_cell
