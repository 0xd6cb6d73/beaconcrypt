-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsFinishTerminal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCounterSource
/-! The concrete native Finish wrapper preserves terminal owner positions and prevents another success after the pending owner is consumed. -/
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
theorem typed_finish_done (typedWire : RegistrationNativeWire.Wire) (index target : Nat) (packet : Option registration.ResponsePacket)
    (reply : RustM (Option Pqxdh.Bytes)) (before after : ModelState) (prior : NativeDone index before.1.1.1.beacons)
    (called : (reply, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup typedWire target packet)).run before)) :
    NativeDone index after.1.1.1.beacons := by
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
  exact finish_body_done setup nativeAmbient selected pairs publicKey challenge candidate root exposed typedWire index target packet
    reply before.1.1.1.beacons finalOwners
    (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.1.1.1).server.world) finalEnv
    (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2) middle prior ran

theorem typed_finish_consumes (typedWire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (application : Pqxdh.Bytes) (before after : ModelState)
    (called : (.ok (some application), after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup typedWire index packet)).run before)) :
    NativeDone index after.1.1.1.beacons := by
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
  exact finish_body_consumes setup nativeAmbient selected pairs publicKey challenge candidate root exposed typedWire index packet
    application before.1.1.1.beacons finalOwners
    (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.1.1.1).server.world) finalEnv
    (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2) middle ran

theorem typed_finish_refuses (typedWire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (reply : RustM (Option Pqxdh.Bytes)) (before after : ModelState) (prior : NativeDone index before.1.1.1.beacons)
    (called : (reply, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup typedWire index packet)).run before)) :
    reply = .ok none := by
  change (reply, after) ∈ support ((simulateQ modelService (do
    let opened ← RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (.inl .get)
    let body ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup typedWire index packet).run opened.beacons).run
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
  change (((reply, finalOwners), finalEnv), middle) ∈ support ((simulateQ modelService
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup typedWire index packet).run before.1.1.1.beacons).run
      (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.1.1.1).server.world))).run
      (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2)) at ran
  rw [finish_body_refuses setup typedWire index packet before.1.1.1.beacons
    (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.1.1.1).server.world) prior,
    simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at ran
  exact congrArg (fun outcome => outcome.1.1.1) ran

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_finish_done' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_finish_done

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_finish_consumes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_finish_consumes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_finish_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.typed_finish_refuses
