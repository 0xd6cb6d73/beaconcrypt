-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsRawFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCounterSource
/-! Successful full typed and public raw Finish calls identify their actual pending owner at the pre-call position. -/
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
theorem finish_body_pending {Auxiliary : Type} (typedWire : RegistrationNativeWire.Wire) (index : Nat)
    (packet : Option registration.ResponsePacket) (owners finalOwners : RegistrationNativeBeaconFrontend.State source)
    (environment finalEnv : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (application : Pqxdh.Bytes)
    (called : ((.ok (some application), finalOwners), finalEnv) ∈ support
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish (n := n) (E := E) (KemSK := KemSK)
        setup typedWire index packet).run owners).run environment)) :
    ∃ owner pending oneTime, owners[index]? = some owner ∧ owner.phase = .initSent pending oneTime := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish, StateT.run_bind, StateT.run_get, pure_bind] at called
  cases found : owners[index]? with
  | none => simp [found, StateT.run_pure] at called
  | some owner =>
    simp only [found] at called
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | established completed | aborted control => simp [phase, StateT.run_pure] at called
    | initSent pending oneTime => exact ⟨owner, pending, oneTime, rfl, phase⟩

theorem typed_finish_pending (typedWire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (application : Pqxdh.Bytes) (before after : ModelState)
    (called : (.ok (some application), after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup typedWire index packet)).run before)) :
    ∃ owner pending oneTime, before.1.1.1.beacons[index]? = some owner ∧ owner.phase = .initSent pending oneTime := by
  change (.ok (some application), after) ∈ support ((simulateQ modelService (do
    let opened ← RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (.inl .get)
    let body ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup typedWire index packet).run opened.beacons).run
      (RegistrationWorldAgreementCompiler.erase opened.server.world)
    simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
      (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body))).run before) at called
  simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
    StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨opening, got, ⟨⟨⟨⟨reply, finalOwners⟩, finalEnv⟩, middle⟩, ran, committed⟩⟩ := called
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
  apply finish_body_pending setup typedWire index packet before.1.1.1.beacons finalOwners
    (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.1.1.1).server.world) finalEnv application
  apply OracleComp.support_simulateQ_run'_subset modelService _
    (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2)
  rw [StateT.run'_eq, support_map]
  exact ⟨_, ran, rfl⟩

theorem raw_finish_pending (index : Nat) (raw : Slice U8) (application : Pqxdh.Bytes) (before after : ModelState)
    (called : (some application, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks (.inl (.inr (.finish index raw))))).run before)) :
    ∃ owner pending oneTime, before.1.1.1.beacons[index]? = some owner ∧ owner.phase = .initSent pending oneTime :=
  typed_finish_pending setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer selected pairs publicKey challenge candidate root exposed
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index _ application before after
    (raw_finish_source setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer selected pairs publicKey challenge candidate root exposed index raw application before after called)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_body_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_body_pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_finish_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_finish_pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.raw_finish_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.raw_finish_pending
