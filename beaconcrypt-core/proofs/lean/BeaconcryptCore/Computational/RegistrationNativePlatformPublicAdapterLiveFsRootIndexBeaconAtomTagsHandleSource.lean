-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsLiteral
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsHandleBase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCounterSource
/-! Actual Create extends the ordered KEM handles; Bundle and Finish retain all earlier handles through their literal source controllers. -/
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
omit primitives in
private theorem output_support {J S Value : Type} {spec : OracleSpec J} (impl : QueryImpl spec (StateT S ProbComp))
    (work : OracleComp spec Value) (state : S) (result : Value × S) (called : result ∈ support ((simulateQ impl work).run state)) :
    result.1 ∈ support work :=
  support_simulateQ_run'_subset impl work state (by rw [StateT.run'_eq, support_map]; exact ⟨result, called, rfl⟩)
local notation "sourceInterpreter" => terminalLiteralService (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
attribute [local irreducible] RegistrationNativeKemBeaconCompiler.beacon RegistrationNativeBeaconFrontend.create RegistrationNativeBeaconFrontend.prepare

theorem typed_create_handles (typedWire : RegistrationNativeWire.Wire)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : ModelState) (result : RustM (Option Nat) × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire (.inr (.create edPin mlPin keyId)))).run before)) :
    HandlePrefix before.1.1.1.beacons result.2.1.1.1.beacons := by
  have sourceCall := (congrArg (fun execution : StateT ModelState ProbComp (RustM (Option Nat)) => result ∈ support (execution.run before))
      (terminal_literal_source setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks typedWire (.inr (.create edPin mlPin keyId)))
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks typedWire (.inr (.create edPin mlPin keyId)) True.intro))).mp called
  obtain ⟨body, ran, finalBeacons, _finalKeys⟩ := native_beacon_source setup checks wire route representation created credential view failure
    allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId) before result sourceCall
  rw [finalBeacons]
  have shape := RegistrationNativeKemBirthCreateShape.create_shape setup source edPin mlPin keyId before.1.1.1.beacons
    (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.1.1.1).server.world)
    body.1.1.1 body.1.1.2 body.1.2 (output_support _ _ _ body ran)
  cases actual : body.1.1.1 with
  | fail error | div =>
    simp only [RegistrationNativeKemBirthCreateShape.Shape, actual] at shape
    simpa only [shape] using handles_refl before.1.1.1.beacons
  | ok reply => cases reply with
    | none =>
      simp only [RegistrationNativeKemBirthCreateShape.Shape, actual] at shape
      simpa only [shape] using handles_refl before.1.1.1.beacons
    | some index =>
      simp only [RegistrationNativeKemBirthCreateShape.Shape, actual] at shape
      obtain ⟨_index, owner, same⟩ := shape
      rw [same]
      exact handles_append _ owner

theorem typed_bundle_handles (typedWire : RegistrationNativeWire.Wire) (target : Nat)
    (before : ModelState) (result : RustM (Option Pqxdh.Bytes) × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire (.inr (.bundle target)))).run before)) :
    HandlePrefix before.1.1.1.beacons result.2.1.1.1.beacons := by
  have sourceCall := (congrArg (fun execution : StateT ModelState ProbComp (RustM (Option Pqxdh.Bytes)) => result ∈ support (execution.run before))
      (terminal_literal_source setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks typedWire (.inr (.bundle target)))
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks typedWire (.inr (.bundle target)) True.intro))).mp called
  change result ∈ support ((simulateQ sourceInterpreter
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (RegistrationNativePlatformPublicAdapterArchivalKemBundle.program setup target))).run before) at sourceCall
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemBundle.program, simulateQ_bind, simulateQ_pure,
    RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at sourceCall
  obtain ⟨opening, got, ⟨body, ran, ⟨current, readCurrent, ⟨stored, committed, ended⟩⟩⟩⟩ := sourceCall
  simp only [terminalLiteralService] at got readCurrent committed
  rw [modelGet before, mem_support_pure_iff] at got
  subst got
  rw [modelGet body.2, mem_support_pure_iff] at readCurrent
  subst readCurrent
  rw [modelPut, mem_support_pure_iff] at committed
  subst committed
  simp only [StateT.run_pure, mem_support_pure_iff] at ended
  subst ended
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose] at ran
  apply handles_full_metadata
  exact RegistrationNativePlatformBundleMetadata.program setup source target before.1.1.1.beacons
    (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.1.1.1).server.world) body.1
    (output_support _ _ _ body ran)

theorem typed_finish_handles (typedWire : RegistrationNativeWire.Wire) (target : Nat) (packet : Option registration.ResponsePacket)
    (reply : RustM (Option Pqxdh.Bytes)) (before after : ModelState)
    (called : (reply, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup typedWire target packet)).run before)) :
    HandlePrefix before.1.1.1.beacons after.1.1.1.beacons := by
  change (reply, after) ∈ support ((simulateQ modelService (do
    let opened ← RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (.inl .get)
    let body ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup typedWire target packet).run opened.beacons).run
      (RegistrationWorldAgreementCompiler.erase opened.server.world)
    simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
      (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body))).run before) at called
  simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
    StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨opening, got, ⟨⟨⟨⟨bodyReply, finalOwners⟩, finalEnv⟩, middle⟩, ran, committed⟩⟩ := called
  rw [modelGet before, mem_support_pure_iff] at got
  subst got
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit, simulateQ_bind,
    simulateQ_pure, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
    StateT.run_bind, mem_support_bind_iff] at committed
  obtain ⟨current, readCurrent, ⟨stored, wrote, ended⟩⟩ := committed
  rw [modelGet middle, mem_support_pure_iff] at readCurrent
  subst readCurrent
  rw [modelPut, mem_support_pure_iff] at wrote
  subst wrote
  simp only [StateT.run_pure, mem_support_pure_iff] at ended
  cases ended
  apply handles_pair_metadata
  exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.finish_keeps_handles setup typedWire target packet
    before.1.1.1.beacons (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.1.1.1).server.world)
    ((reply, finalOwners), finalEnv) (output_support _ _ _ (((reply, finalOwners), finalEnv), middle) ran)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_create_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_create_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_bundle_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_bundle_handles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_finish_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_finish_handles
