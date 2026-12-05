-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosureExecution
/-! One saved key-free client runs the literal current frontend with the original complete record mode O/P ledger and every advertised live getter over the ongoing opaque World. Original Finish bytes, raw observation mode, shared hidden test bit, repeated tests, fresh calls and original admission gates remain in the actual free controllers. The initial-record selectedSlot is fixed to n, outside every Fin n slot, so initial records use known branches. Getter receipts survive selected-material stopping; an outer frontend/ledger continuation has no value on such a stop. Physical-source transport, executable semantic freshness and the cryptographic multi-test bound remain separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClient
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
    (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (roots : RegistrationServerReferenceRestore.Roots) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode) A)
    (front : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveFrontend.Local source KemSK P mode)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure.State n KemSK ProviderState source) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec
      (Option (A × RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveFrontend.Local source KemSK P mode) ×
        RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure.State n KemSK ProviderState source) :=
  ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure.handler setup wire sign seed scalar candidate provider nonces
    prior parent target nonce next route read created credential roots)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveFrontend.compile setup.source.crypto wire serverKid bounds
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign
          selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame
          erased helper writer n knownKeys placeholder) mode work front)).run).run before


/-- The full original record interface, unchanged multi-test/fresh ledger, actual mutable frontend and all current live getters cannot inspect the selected full76 prior cell. This is literal saved-tree equality, without giving the executable client the selected key, hidden semantic graph or source snapshots. -/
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
    (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (roots : RegistrationServerReferenceRestore.Roots) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode) A)
    (front : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveFrontend.Local source KemSK P mode)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure.State n KemSK ProviderState source) :
    client setup checks route read wire source sign seed scalar candidate provider nonces
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer knownKeys placeholder created credential roots serverKid bounds mode work front before =
    client setup checks route read wire source sign seed scalar candidate provider nonces
      prior parent target nonce next selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer knownKeys placeholder created credential roots serverKid bounds mode work front before := by
  unfold client
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure.selected_cell]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClient.selected_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClient.selected_cell
