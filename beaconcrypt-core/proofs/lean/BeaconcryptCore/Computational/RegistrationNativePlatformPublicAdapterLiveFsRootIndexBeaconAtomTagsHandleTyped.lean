-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsTypedTerminal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHandleSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHandleBase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCounterSource
/-! Every actual typed callback and adaptive typed continuation retains each earlier owner handle at its original position. -/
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
local notation "typedOther" => typed_other_frame setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "createPrefix" => typed_create_handles setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "bundlePrefix" => typed_bundle_handles setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "finishPrefix" => typed_finish_handles setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler
  RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
  RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformPublicAdapterArchivalKemBundle.program
  RegistrationNativeKemBeaconCompiler.beacon RegistrationNativeBeaconFrontend.create RegistrationNativeBeaconFrontend.prepare

theorem typed_handle_prefix (typedWire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : ModelState) (result : RegistrationNativeRawAdapter.TypedSpec.Range query × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire query)).run before)) :
    HandlePrefix before.1.1.1.beacons result.2.1.1.1.beacons := by
  cases query with
  | inl coin =>
    exact handles_equal _ _ (congrArg (List.map RegistrationNativeBeaconFrontend.Owner.kemHandle)
      (typedOther typedWire (.inl coin) before result trivial called))
  | inr command =>
    cases command with
    | create edPin mlPin keyId => exact createPrefix typedWire edPin mlPin keyId before result called
    | bundle target => exact bundlePrefix typedWire target before result called
    | finish target packet =>
      exact finishPrefix (RegistrationNativePlatformOrdinaryExperiment.canonicalWire typedWire) target packet result.1 before result.2
        (by
          unfold RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler at called
          exact called)
    | build handle application =>
      exact handles_equal _ _ (congrArg (List.map RegistrationNativeBeaconFrontend.Owner.kemHandle)
        (typedOther typedWire (.inr (.build handle application)) before result trivial called))
    | accept packet =>
      exact handles_equal _ _ (congrArg (List.map RegistrationNativeBeaconFrontend.Owner.kemHandle)
        (typedOther typedWire (.inr (.accept packet)) before result trivial called))
    | hmac key message =>
      exact handles_equal _ _ (congrArg (List.map RegistrationNativeBeaconFrontend.Owner.kemHandle)
        (typedOther typedWire (.inr (.hmac key message)) before result trivial called))
    | hash bytes =>
      exact handles_equal _ _ (congrArg (List.map RegistrationNativeBeaconFrontend.Owner.kemHandle)
        (typedOther typedWire (.inr (.hash bytes)) before result trivial called))
    | serverSend key plaintext =>
      exact handles_equal _ _ (congrArg (List.map RegistrationNativeBeaconFrontend.Owner.kemHandle)
        (typedOther typedWire (.inr (.serverSend key plaintext)) before result trivial called))
    | serverRaw raw =>
      exact handles_equal _ _ (congrArg (List.map RegistrationNativeBeaconFrontend.Owner.kemHandle)
        (typedOther typedWire (.inr (.serverRaw raw)) before result trivial called))
    | beaconSend owner plaintext =>
      exact handles_equal _ _ (congrArg (List.map RegistrationNativeBeaconFrontend.Owner.kemHandle)
        (typedOther typedWire (.inr (.beaconSend owner plaintext)) before result trivial called))
    | beaconRaw owner raw =>
      exact handles_equal _ _ (congrArg (List.map RegistrationNativeBeaconFrontend.Owner.kemHandle)
        (typedOther typedWire (.inr (.beaconRaw owner raw)) before result trivial called))

theorem typed_program_handle_prefix {Value : Type} (typedWire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire) work)).run before)) :
    HandlePrefix before.1.1.1.beacons result.2.1.1.1.beacons := by
  rw [← QueryImpl.simulateQ_compose] at called
  exact OracleComp.simulateQ_run_preserves_inv_of_query _ (fun current : ModelState => HandlePrefix before.1.1.1.beacons current.1.1.1.beacons)
    (fun query current prior next reached => handles_trans _ _ _ prior
      (typed_handle_prefix setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer selected pairs publicKey challenge candidate root exposed typedWire query current next
        (by simpa only [QueryImpl.apply_compose] using reached)))
    work before (handles_refl _) result called

theorem query_handle_frame (query : (WordSpec).Domain) (notPut : ∀ next, query ≠ .inl (.inl (.put next)))
    (before : ModelState) (result : (WordSpec).Range query × ModelState)
    (called : result ∈ support ((modelService query).run before)) :
    HandlePrefix before.1.1.1.beacons result.2.1.1.1.beacons := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.root_model_beacons
    setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer selected pairs publicKey challenge candidate root exposed query before result called]
  rcases query with (native | current) | kernel
  · cases native
    all_goals first | exact handles_refl _ | exact False.elim (notPut _ rfl)
  · exact handles_refl _
  · exact handles_refl _
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_handle_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_handle_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_program_handle_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_program_handle_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.query_handle_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.query_handle_frame
