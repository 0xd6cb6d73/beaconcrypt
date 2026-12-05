-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishBody
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCounterSource
/-! The literal native Get, complete Finish body and final Get/Put retain the successful selected atom read under any private root interpreter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish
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

theorem typed_finish_read (typedWire : RegistrationNativeWire.Wire) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (packet : registration.ResponsePacket) (before after : ModelState)
    (found : before.1.1.1.beacons[index]? = some owner) (handle : owner.kemHandle = selected)
    (pair : MlKem768PublicKey × KemSK) (present : before.1.2.1.1.keys[selected]? = some pair)
    (target : PqxdhPhase2InputBytes.ciphertext packet.public.kem_cipher_text = challenge) (application : Pqxdh.Bytes)
    (called : (.ok (some application), after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup typedWire index (some packet))).run before)) :
    ∃ read ∈ after.1.2.2.drop before.1.2.2.length, read.word = .atom ∧ ∃ value, read.reply = .Some value := by
  change (.ok (some application), after) ∈ support ((simulateQ modelService (do
    let opened ← RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (.inl .get)
    let body ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup typedWire index (some packet)).run opened.beacons).run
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
  exact body_read setup nativeAmbient selected pairs publicKey challenge candidate root exposed typedWire index owner packet
    before.1.1.1.beacons finalOwners found handle target application
    (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.1.1.1).server.world) finalEnv
    (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2) middle pair present ran


omit primitives in
private theorem singleton_of_mem {T : Type} (items : List T) (item : T) (present : item ∈ items) (bound : items.length ≤ 1) : items = [item] := by
  cases items with
  | nil => cases present
  | cons head tail =>
    have empty : tail = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at bound
      omega
    cases empty
    have same : item = head := List.mem_singleton.mp present
    cases same
    rfl

theorem typed_finish_atom (typedWire : RegistrationNativeWire.Wire) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (packet : registration.ResponsePacket) (before after : ModelState)
    (found : before.1.1.1.beacons[index]? = some owner) (handle : owner.kemHandle = selected)
    (pair : MlKem768PublicKey × KemSK) (present : before.1.2.1.1.keys[selected]? = some pair)
    (target : PqxdhPhase2InputBytes.ciphertext packet.public.kem_cipher_text = challenge) (application : Pqxdh.Bytes)
    (called : (.ok (some application), after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup typedWire index (some packet))).run before)) :
    ∃ read, after.1.2.2.drop before.1.2.2.length = [read] ∧ read.word = .atom ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted read.original ∧ ∃ value, read.reply = .Some value := by
  obtain ⟨read, member, word, value, reply⟩ := typed_finish_read setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed typedWire index owner packet before after found handle pair present target application called
  have bounded := model_program_bound setup nativeAmbient selected pairs publicKey challenge candidate root exposed _ 1
    (RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.beacon_bound setup typedWire index (some packet)) before after (.ok (some application)) called
  obtain ⟨fresh, history, valid⟩ := model_program_admitted setup nativeAmbient selected pairs publicKey challenge candidate root exposed _
    (RegistrationNativePlatformPublicAdapterArchivalWordAdmission.beacon_admitted setup typedWire index (some packet)) before after (.ok (some application)) called
  have suffix : after.1.2.2.drop before.1.2.2.length = fresh := by rw [history, List.drop_append_length]
  have memberFresh : read ∈ fresh := by simpa only [suffix] using member
  have cap : fresh.length ≤ 1 := by rw [history, List.length_append] at bounded; omega
  exact ⟨read, suffix.trans (singleton_of_mem fresh read memberFresh cap), word, valid read memberFresh, value, reply⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.typed_finish_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.typed_finish_read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.typed_finish_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.typed_finish_atom
