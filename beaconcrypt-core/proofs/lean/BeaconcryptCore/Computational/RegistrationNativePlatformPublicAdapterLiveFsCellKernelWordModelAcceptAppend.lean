-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptStore
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK P E R Error World : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platformOps : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
  (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual successful typed Accept produces the same native handle and a reference-only roster whose private restoration is the complete post-Server state. -/
theorem typedAccept_append (packet : registration.InitPacket) (handle : Nat)
    (before after : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.Invariant setup.hmac before.1)
    (descriptors : RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors
      (fun selectedRoot => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted selectedRoot.original) before.2)
    (referenced : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced before.1.2.1 store)
    (initial : before.1.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore before.1.2.1.roots render store)
    (called : (.ok (some handle), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    ∃ (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
      (next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n)) (index : Nat),
      after.2.retained = before.2.retained ++ [binding] ∧ binding.handle = handle ∧ binding.context.packet = packet ∧
      handle = store.sessions.length ∧ next.sessions = store.sessions ++ [some (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding)] ∧
      after.1.2.2[index]? = some (some binding.root.key) ∧
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference next handle = some binding.root.key ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced after.1.2.1 next ∧
      after.1.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore after.1.2.1.roots
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.maskLocal next := by
  have joint := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptJoint.typedAccept_leaf setup checks
    RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    selected pairs publicKey challenge candidate exposed packet handle before after prior descriptors
  have called' := called
  unfold RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther at called'
  obtain ⟨binding, index, bound, appended, handleEq, packetEq, original, recordedWord, ref, restored, leaf, roster, leafCache, reached⟩ := joint called'
  have kept := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program_keeps setup ambient selected pairs publicKey challenge candidate exposed
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) before (.ok (some handle), after) prior.1 called
  obtain ⟨leafStore, sessionsEq, leafReferenced, leafServer⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptStore.leaf_store before.1.2.1 after.1.2.1 render store before.1.1.1.1.server leaf.1.1.1.server
      initial referenced kept.2 roster
  have leafServer' : leaf.1.1.1.server = RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore leaf.2.1.roots id leafStore := by
    simpa [leafCache] using leafServer
  have value : leaf.2.1.roots binding.root.key = binding.accepted.root.bytes := by
    have rootEq := congrArg (fun agreement : agreement.ServerAgreement => agreement.root.bytes) restored
    simpa [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer, leafCache] using rootEq
  have reached' := reached
  change (.ok (some handle), after.1) ∈ support ((modelService (.inl (.inr (.retain binding.accepted)))).run leaf) at reached'
  obtain ⟨next, retained, postServer, platformEq, historyEq, cacheEq, referenceEq⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.model_retain_restored configuration created credential
      selected pairs publicKey challenge candidate exposed binding id leafStore leaf after.1 handle leafServer' value reached'
  have finalInv := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordValues.retained_program setup ambient selected pairs publicKey challenge candidate exposed
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) before (.ok (some handle), after) prior called
  have recorded : binding.root.key ∈ after.1.2.1.used := finalInv.2.1 _ (List.mem_of_getElem? ref)
  have nextReferenced := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRoster.retain_referenced after.1.2.1
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding) leafStore next handle leafReferenced
    (by simpa [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer] using recorded) retained
  have retainedEq : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding) leafStore = .ok (some handle, next) := by
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained, StateT.run] at retained
    cases action : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding) leafStore with
    | fail error => simp [action] at retained
    | div => simp [action] at retained
    | ok result =>
      rcases result with ⟨option, state⟩
      simp only [action, mem_support_pure_iff, Prod.mk.injEq, RustM.ok.injEq] at retained
      obtain ⟨choiceEq, stateEq⟩ := retained
      subst option
      subst state
      rfl
  have handleLen := (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding) leafStore next handle retainedEq).1
  have nextRoster : next.sessions = store.sessions ++ [some (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer binding)] := by
    unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain at retainedEq
    split at retainedEq <;> cases retainedEq
    rw [sessionsEq]
  refine ⟨binding, next, index, appended, handleEq, packetEq, ?_, nextRoster, ref, referenceEq, nextReferenced, ?_⟩
  · simpa only [sessionsEq] using handleLen
  · simpa only [leafCache, id_eq] using postServer


#guard_full_output_values typedAccept_append includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptJoint.typedAccept_leaf, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient.model_retain_restored, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend.typedAccept_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend.typedAccept_append
