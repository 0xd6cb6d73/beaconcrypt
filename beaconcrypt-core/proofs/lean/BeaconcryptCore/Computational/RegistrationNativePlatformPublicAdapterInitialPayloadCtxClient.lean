-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTrackedClient
/-! One concrete executable initial-payload CTX client closes the current Build/Finish stages, actual masked backend and canonical World. The frontend contains the single actual platform state. Trusted markers retain an actual challenged-demand slot; the selected key and hash cache are absent from the executable interface. Source nonce-stop and global eligible ideal-view comparisons remain separate obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient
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

noncomputable def compile (tracker : Tracker n := {}) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadTrackedClient.compile
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign
      selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer selectedSlot knownKeys placeholder)
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
    setup.source.crypto wire serverKeyId bounds bit work monitor frontBefore closeBefore tracker

/-- Private tracking erases to the same complete current compiled stage/client, including monitor, ledger, frontend, backend and World state. -/
theorem tracking_erases (tracker : Tracker n) :
    Prod.map id Prod.fst <$> compile setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor frontBefore closeBefore tracker =
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.typedClient setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      selectedSlot knownKeys placeholder
      (RegistrationNativeFullCompiler.compile setup.source.crypto wire serverKeyId bounds .P
        (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor)) frontBefore closeBefore :=
  RegistrationNativePlatformPublicAdapterInitialPayloadTrackedClient.source _ _ _ _ _ _ _ _ _ _ _ _

/-- The selected auxiliary known-table cell affects no executable query, private tracked slot or callback result. -/
theorem selected_cell_erased (replacement : CtxRomAuth.CtxKey) (tracker : Tracker n) :
    compile setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      selectedSlot (Function.update knownKeys selectedSlot replacement) placeholder serverKeyId bounds bit work monitor frontBefore closeBefore tracker =
    compile setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor frontBefore closeBefore tracker := by
  unfold compile
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler_selected_cell]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.tracking_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.tracking_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.selected_cell_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.selected_cell_erased
