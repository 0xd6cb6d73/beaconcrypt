-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsFinishTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsReport
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCounterSource
/-! A successful public raw Finish is the same complete decoded typed callback; it consumes the owner and retains its own root report. -/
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

theorem raw_finish_source (index : Nat) (raw : Slice U8) (application : Pqxdh.Bytes) (before after : ModelState)
    (called : (some application, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks (.inl (.inr (.finish index raw))))).run before)) :
    (.ok (some application), after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup canonical index
        (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)))).run before) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, simulateQ_map, StateT.run_map] at called
  obtain ⟨⟨reply, next⟩, reached, same⟩ := mem_support_map_peel _ _ called
  cases reply with
  | fail error | div => cases same
  | ok reply =>
    change (some application, after) = (reply, next) at same
    cases same
    exact reached

theorem raw_finish_consumes (index : Nat) (raw : Slice U8) (application : Pqxdh.Bytes) (before after : ModelState)
    (called : (some application, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks (.inl (.inr (.finish index raw))))).run before)) :
    NativeDone index after.1.1.1.beacons :=
  typed_finish_consumes setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer selected pairs publicKey challenge candidate root exposed canonical index _ application before after
    (raw_finish_source setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer selected pairs publicKey challenge candidate root exposed index raw application before after called)

theorem raw_finish_no_repeat (index : Nat) (raw : Slice U8) (application : Pqxdh.Bytes) (before after : ModelState)
    (prior : NativeDone index before.1.1.1.beacons)
    (called : (some application, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks (.inl (.inr (.finish index raw))))).run before)) : False := by
  have actual := raw_finish_source setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer selected pairs publicKey challenge candidate root exposed index raw application before after called
  have rejected := typed_finish_refuses setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer selected pairs publicKey challenge candidate root exposed canonical index _ (.ok (some application)) before after prior actual
  cases rejected

theorem raw_finish_report (index : Nat) (raw : Slice U8) (application : Pqxdh.Bytes) (before after : ModelState)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (packet : registration.ResponsePacket)
    (decoded : RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = some packet)
    (found : before.1.1.1.beacons[index]? = some owner) (handle : owner.kemHandle = selected)
    (pair : MlKem768PublicKey × KemSK) (installed : before.1.2.1.1.keys[selected]? = some pair)
    (target : PqxdhPhase2InputBytes.ciphertext packet.public.kem_cipher_text = challenge)
    (called : (some application, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks (.inl (.inr (.finish index raw))))).run before)) :
    ∃ coordinate, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastTag
      (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report before.1.2.2 after.1.2.2) = some coordinate := by
  have actual := raw_finish_source setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer selected pairs publicKey challenge candidate root exposed index raw application before after called
  rw [decoded] at actual
  obtain ⟨read, suffix, atom, allowed, replied⟩ := RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.typed_finish_atom
    setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer selected pairs publicKey challenge candidate root exposed canonical index owner packet before after found handle pair installed target application actual
  exact ⟨RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message read.original,
    report_singleton_atom _ _ read suffix atom allowed replied⟩
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.raw_finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.raw_finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.raw_finish_consumes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.raw_finish_consumes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.raw_finish_no_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.raw_finish_no_repeat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.raw_finish_report' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.raw_finish_report

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.raw_finish_report includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.raw_finish_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.typed_finish_atom]
