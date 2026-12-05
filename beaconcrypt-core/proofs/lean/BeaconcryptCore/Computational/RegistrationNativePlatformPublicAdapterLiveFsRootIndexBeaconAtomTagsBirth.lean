-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsRawFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsFinishCut
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandlesTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsReport
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCounterSource
/-! A historical Finish receipt keeps the actual raw callback, its old owner and installed pool row, and its own reported tag. Later ciphertext linkage can therefore identify an opaque root without comparing root bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
variable [primitives : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
local notation "nativeAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService
  setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)


variable (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp)) (exposed : Bool)
local notation "ModelState" => WordState × Cache
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup nativeAmbient selected pairs publicKey challenge candidate root exposed
local notation "modelGet" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_get setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "modelPut" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_put setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

open RegistrationNativeSecretWordLifecycleOwnerPhase (NativeDone)
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

/-- A proof-only receipt for one successful raw Finish at its actual historical Word states. -/
def FinishBirth (index handle : Nat) (raw : Slice U8) (tag : Option PqxdhCorrelatedExtractFamily.Message) : Prop :=
  ∃ (before after : ModelState) (application : Pqxdh.Bytes) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (pair : MlKem768PublicKey × KemSK),
    before.1.1.1.beacons[index]? = some owner ∧ owner.kemHandle = handle ∧
    before.1.2.1.1.keys[handle]? = some pair ∧
    (some application, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks (.inl (.inr (.finish index raw))))).run before) ∧
    tag = RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastTag
      (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report before.1.2.2 after.1.2.2)

local notation "Birth" => FinishBirth (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed

/-- Actual successful Finish supplies its own pending owner and historical pool row. -/
theorem raw_finish_birth (index : Nat) (raw : Slice U8) (application : Pqxdh.Bytes) (before after : ModelState)
    (valid : RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.RootValid pairs before)
    (called : (some application, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks (.inl (.inr (.finish index raw))))).run before)) :
    ∃ (owner : RegistrationNativeBeaconFrontend.Owner source), before.1.1.1.beacons[index]? = some owner ∧
      Birth index owner.kemHandle raw (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastTag
        (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report before.1.2.2 after.1.2.2)) := by
  obtain ⟨owner, pending, oneTime, found, _phase⟩ := raw_finish_pending setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed index raw application before after called
  obtain ⟨pair, installed, _public⟩ := RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.valid_row _ _ valid index owner found
  exact ⟨owner, found, before, after, application, owner, pair, found, rfl, installed, called, rfl⟩

/-- Matching the stored private handle and actual decoded challenge makes the historical root tag present. -/
theorem birth_tag (index handle : Nat) (raw : Slice U8) (tag : Option PqxdhCorrelatedExtractFamily.Message)
    (born : Birth index handle raw tag) (selectedHandle : handle = selected) (packet : registration.ResponsePacket)
    (decoded : RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = some packet)
    (target : PqxdhPhase2InputBytes.ciphertext packet.public.kem_cipher_text = challenge) : tag.isSome = true := by
  obtain ⟨before, after, application, owner, pair, found, handleEq, installed, called, tagged⟩ := born
  obtain ⟨coordinate, reported⟩ := raw_finish_report setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed index raw application before after
    owner packet decoded found (handleEq.trans selectedHandle) pair (selectedHandle ▸ installed) target called
  rw [tagged, reported]
  rfl
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.FinishBirth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.FinishBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.raw_finish_birth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.raw_finish_birth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.birth_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.birth_tag
