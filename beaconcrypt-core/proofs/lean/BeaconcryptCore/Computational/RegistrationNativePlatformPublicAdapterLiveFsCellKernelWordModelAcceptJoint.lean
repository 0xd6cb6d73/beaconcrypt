-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint
/-! Join the actual accepted reference with the pre-retain native session roster. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptJoint
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)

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


local notation "ModelState" => WordState × (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
local notation "root" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac
variable (exposed : Bool)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
  setup nativeAmbient selected pairs publicKey challenge candidate root exposed

attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire

/-- The actual Binding and its private root reference reach a retain leaf with precisely the incoming Server roster. -/
theorem typedAccept_leaf (packet : registration.InitPacket) (handle : Nat)
    (before after : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Invariant setup.hmac before.1)
    (descriptors : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
      (fun selectedRoot => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted selectedRoot.original) before.2)
    (called : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    ∃ binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding, ∃ index, ∃ bound : index < after.1.1.2.2.length,
      after.2.retained = before.2.retained ++ [binding] ∧ binding.handle = handle ∧ binding.context.packet = packet ∧
      after.1.1.2.2[index].original = binding.root.original ∧ after.1.1.2.2[index].word = binding.root.word ∧
      after.1.2.2[index]? = some (some binding.root.key) ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native after.1.2.1.roots
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding) = binding.accepted ∧
      ∃ leaf, leaf.1.1.1.server.sessions = before.1.1.1.1.server.sessions ∧ leaf.2 = after.1.2 ∧
        (.ok (some handle), after.1) ∈ support ((modelService (.inl (.inr (.retain binding.accepted)))).run leaf) := by
  obtain ⟨binding, index, bound, appended, handleEq, packetEq, original, recordedWord, ref, restored, targetLeaf, targetCalled, cacheEq⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.typedAccept_general setup nativeAmbient selected pairs publicKey challenge candidate exposed checks
      packet handle before after prior descriptors called
  have erasedSupport : (.ok (some handle), after.1) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before.1) := by
    rw [← RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase]
    simp only [support_map, Set.mem_image]
    exact ⟨(.ok (some handle), after), called, rfl⟩
  obtain ⟨accepted, leaf, roster, reached⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.typedAccept_leaf setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed packet before.1 after.1 handle erasedSupport
  have firstSlot := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.retain_slot setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed accepted leaf after.1 handle reached
  have secondSlot := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.retain_slot setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed binding.accepted targetLeaf after.1 handle targetCalled
  have same : accepted = binding.accepted := by
    have equal := firstSlot.symm.trans secondSlot
    simpa only [Option.some.injEq, peer.ConsumedRegistration.mk.injEq] using equal
  subst accepted
  have leafCache := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.retain_cache setup nativeAmbient selected pairs publicKey challenge candidate exposed
    binding.accepted leaf after.1 (.ok (some handle)) reached
  exact ⟨binding, index, bound, appended, handleEq, packetEq, original, recordedWord, ref, restored, leaf, roster, leafCache.symm, reached⟩

#guard_full_output_values typedAccept_leaf includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.typedAccept_general, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.typedAccept_leaf, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.retain_slot, RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptJoint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptJoint.typedAccept_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptJoint.typedAccept_leaf
