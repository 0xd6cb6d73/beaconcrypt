-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomRoster
/-! The selected producer retains the exact same-run raw Finish support and historical installed pool row, before any public ledger update. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
section Service
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "ServiceState" => (ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List Entry
local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)
local notation "selectedService" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration created credential
  selected pairs publicKey challenge candidate
local notation "ClientSt" => ClientState n source KemSK
local notation "RecordSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK)
  PqxdhDeploymentInterface.Mode.P

local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "wordModel" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
  (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
  selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
local notation "rawCall" => fun (index : Nat) (raw : Slice U8) => RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks (Sum.inl (Sum.inr (RegistrationNativePlatformPublicAdapterInterface.Command.finish index raw)))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Erasure retains the actual old/new Word states of a successful raw Finish in the producer service. -/
theorem service_raw_finish_source (selectedAccept ordinal index : Nat) (raw : Slice U8) (application : Pqxdh.Bytes)
    (observed : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) (before after : ServiceState)
    (called : ((some application, observed), after) ∈ support ((selectedService selectedAccept (.inl (.inl (ordinal, .inl (.inr (.finish index raw)))))).run before)) :
    (some application, after.1.1) ∈ support ((simulateQ (wordModel
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed (n := n) (source := source) (KemSK := KemSK) selectedAccept (.inl (.inl (ordinal, .inl (.inr (.finish index raw)))))))
      (rawCall index raw)).run before.1.1) := by
  let query : (Indexed).Domain := .inl (.inl (ordinal, .inl (.inr (.finish index raw))))
  let impl := wordModel (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed (n := n) (source := source) (KemSK := KemSK) selectedAccept query)
  have erased := RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.native_erase configuration created credential
    selected pairs publicKey challenge candidate selectedAccept (liftM ((Indexed).query query)) before
  simp only [simulateQ_spec_query] at erased
  have native : ((some application, observed), after.1.1) ∈ support ((simulateQ impl
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)).run before.1.1) := by
    rw [← erased, support_map]
    exact ⟨((some application, observed), after), called, rfl⟩
  change ((some application, observed), after.1.1) ∈ support ((simulateQ impl
    ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord (rawCall index raw)).run [])).run before.1.1) at native
  rw [← RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_erase (rawCall index raw) [],
    simulateQ_map, StateT.run_map, support_map]
  exact ⟨((some application, observed), after.1.1), native, rfl⟩

/-- A stored proof-only historical receipt uses the actual native interpreter at its real exposure choice. -/
def LiveBirth (index handle : Nat) (raw : Slice U8) (tag : Option PqxdhCorrelatedExtractFamily.Message) : Prop :=
  ∃ exposed, FinishBirth (n := n) setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
      configuration.agreement.representation created credential configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed index handle raw tag

local notation "liveBirth" => LiveBirth (n := n) configuration created credential selected pairs publicKey challenge candidate

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The same-run callback supplies the old owner, old pool row and tag receipt. -/
theorem service_finish_birth (selectedAccept ordinal index : Nat) (raw : Slice U8) (application : Pqxdh.Bytes)
    (observed : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) (before after : ServiceState)
    (valid : RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.RootValid pairs before.1.1)
    (called : ((some application, observed), after) ∈ support ((selectedService selectedAccept (.inl (.inl (ordinal, .inl (.inr (.finish index raw)))))).run before)) :
    ∃ owner : RegistrationNativeBeaconFrontend.Owner source, before.1.1.1.1.1.beacons[index]? = some owner ∧
      liveBirth index owner.kemHandle raw (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.lastTag
        (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report before.1.1.1.2.2 after.1.1.1.2.2)) := by
  have native := service_raw_finish_source configuration created credential selected pairs publicKey challenge candidate
    selectedAccept ordinal index raw application observed before after called
  obtain ⟨owner, found, born⟩ := raw_finish_birth setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
      configuration.agreement.representation created credential configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed (n := n) (source := source) (KemSK := KemSK) selectedAccept (.inl (.inl (ordinal, .inl (.inr (.finish index raw))))))
    index raw application before.1.1 after.1.1 valid native
  exact ⟨owner, found, _, born⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A successful raw Finish consumes that exact owner position in the monitored service. -/
theorem service_finish_consumes (selectedAccept ordinal index : Nat) (raw : Slice U8) (application : Pqxdh.Bytes)
    (observed : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) (before after : ServiceState)
    (called : ((some application, observed), after) ∈ support ((selectedService selectedAccept (.inl (.inl (ordinal, .inl (.inr (.finish index raw)))))).run before)) :
    RegistrationNativeSecretWordLifecycleOwnerPhase.NativeDone index after.1.1.1.1.1.beacons := by
  exact raw_finish_consumes setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
      configuration.agreement.representation created credential configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed (n := n) (source := source) (KemSK := KemSK) selectedAccept (.inl (.inl (ordinal, .inl (.inr (.finish index raw))))))
    index raw application before.1.1 after.1.1
    (service_raw_finish_source configuration created credential selected pairs publicKey challenge candidate selectedAccept ordinal index raw application observed before after called)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A previously consumed owner cannot produce another successful raw Finish in the monitored service. -/
theorem service_finish_no_repeat (selectedAccept ordinal index : Nat) (raw : Slice U8) (application : Pqxdh.Bytes)
    (observed : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) (before after : ServiceState)
    (done : RegistrationNativeSecretWordLifecycleOwnerPhase.NativeDone index before.1.1.1.1.1.beacons)
    (called : ((some application, observed), after) ∈ support ((selectedService selectedAccept (.inl (.inl (ordinal, .inl (.inr (.finish index raw)))))).run before)) : False := by
  exact raw_finish_no_repeat setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
      configuration.agreement.representation created credential configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed (n := n) (source := source) (KemSK := KemSK) selectedAccept (.inl (.inl (ordinal, .inl (.inr (.finish index raw))))))
    index raw application before.1.1 after.1.1 done
    (service_raw_finish_source configuration created credential selected pairs publicKey challenge candidate selectedAccept ordinal index raw application observed before after called)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual decoded challenge linkage makes a stored monitored receipt tag present. -/
theorem live_birth_tag (index handle : Nat) (raw : Slice U8) (tag : Option PqxdhCorrelatedExtractFamily.Message)
    (born : liveBirth index handle raw tag) (selectedHandle : handle = selected) (packet : registration.ResponsePacket)
    (decoded : RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = some packet)
    (target : PqxdhPhase2InputBytes.ciphertext packet.public.kem_cipher_text = challenge) : tag.isSome = true := by
  obtain ⟨exposed, born⟩ := born
  exact birth_tag setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
      configuration.agreement.representation created credential configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) exposed index handle raw tag born selectedHandle packet decoded target

end Service
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.service_raw_finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.service_raw_finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.LiveBirth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.LiveBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.service_finish_birth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.service_finish_birth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.service_finish_no_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.service_finish_no_repeat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.live_birth_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.live_birth_tag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.service_finish_consumes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.service_finish_consumes
