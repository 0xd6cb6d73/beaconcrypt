-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsTypedTerminal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsFinishTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCounterSource
/-! Every observed raw, post-processing and indexed callback preserves actual consumed Beacon owner positions. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
open RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates (Creates)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "sourceInterpreter" => terminalLiteralService (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "literal_source" => terminal_literal_source (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "queryFrame" => query_terminal_frame (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
omit primitives in
private theorem post_literal (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalRootClient.post (n := n) (source := source) (E := E) setup query).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK)) := by
  cases query with
  | inl coin =>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootClient.post,
      RegistrationNativePlatformPublicAdapterArchivalKemPost.free, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]
  | inr query =>
    cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalRootClient.post,
      RegistrationNativePlatformPublicAdapterArchivalKemPost.free, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]

private theorem post_done (index : Nat) (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain) (before : ModelState)
    (result : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Range query × ModelState) (prior : NativeDone index before.1.1.1.beacons)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordClient.word setup checks (.inr (.inr query)))).run before)) :
    NativeDone index result.2.1.1.1.beacons := by
  have sourceCall := (congrArg (fun execution : StateT ModelState ProbComp _ => result ∈ support (execution.run before))
      (literal_source (RegistrationNativePlatformPublicAdapterArchivalRootClient.post setup query) (post_literal setup query))).mp called
  cases query with
  | inl coin =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootClient.post,
      RegistrationNativePlatformPublicAdapterArchivalKemPost.free, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, terminalLiteralService] at sourceCall
    exact queryFrame (.inl (.inl (.world (.inl coin)))) (by intro next same; cases same) (by intro same; cases same) before result prior sourceCall
  | inr request =>
    cases request with
    | hmac key message =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootClient.post, simulateQ_spec_query, terminalLiteralService] at sourceCall
      exact queryFrame (.inr (.inr (key, message))) (by intro next same; cases same) (by intro same; cases same) before result prior sourceCall
    | hash bytes =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootClient.post,
        RegistrationNativePlatformPublicAdapterArchivalKemPost.free, RegistrationNativeKemBeaconCompiler.trusted,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, terminalLiteralService] at sourceCall
      exact queryFrame (.inl (.inl (.world (.inr (.hash bytes))))) (by intro next same; cases same) (by intro same; cases same) before result prior sourceCall

theorem indexed_done (index : Nat)
    (query : (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (before : ModelState)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).Range query × ModelState)
    (prior : NativeDone index before.1.1.1.beacons)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord (E := E) setup checks query)).run before)) :
    NativeDone index result.2.1.1.1.beacons := by
  rcases query with ((⟨ordinal, low⟩ | (get | post)) | handle)
  · change result ∈ support ((simulateQ modelService ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks low)).run [])).run before) at called
    have forgot : (result.1.1, result.2) ∈ support ((simulateQ modelService
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks low)).run before) := by
      rw [← RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_erase
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks low) [],
        simulateQ_map, StateT.run_map, support_map]
      exact ⟨result, called, rfl⟩
    exact typed_program_done setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      index RegistrationNativeConcreteCodec.wire _ before (result.1.1, result.2) prior forgot
  · exact queryFrame (.inl (.inl .get)) (by intro next same; cases same) (by intro same; cases same) before result prior
      (by simpa only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
        RegistrationNativePlatformPublicAdapterArchivalWordClient.word, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
        simulateQ_spec_query] using called)
  · exact post_done setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed index post before result prior called
  · exact queryFrame (.inr (.inl (.inl (.inr (.inl (.reveal handle)))))) (by intro next same; cases same) (by intro same; cases same) before result prior
      (by simpa only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord, simulateQ_spec_query] using called)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.indexed_done' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.indexed_done
