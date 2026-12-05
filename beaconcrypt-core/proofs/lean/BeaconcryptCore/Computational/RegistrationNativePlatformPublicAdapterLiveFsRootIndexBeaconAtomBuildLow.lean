-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuildTyped
import BeaconcryptCore.Computational.RegistrationNativeTargetRawSuccess
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser
/-! The original raw Build callback retains its exact source producer ciphertext through both private observers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild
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


local notation "Receipt" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "actualTyped" => (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
  (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query))


local notation "Obs" => RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs
local notation "observed" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The original Slice-only raw Build reply has the exact ciphertext of its pre-consumption producer. -/
theorem low_build_ciphertext (handle : Nat) (application : Option (Slice U8))
    (response : PqxdhServerRegistrationPublication.Response)
    (before after : ((ModelState × Receipt) × Obs) × List Entry)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before.1.1)
    (called : (some response, after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2) observed)
      (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter (.inl (.inr (.build handle application)))))).run before)) :
    ∃ binding ∈ before.1.1.2.retained, binding.handle = handle ∧
      RegistrationNativeResponseCiphertext.EncodedFrom RegistrationNativePlatformConcreteSource.wire.encodeResponse
        binding.accepted.pending.kem_ciphertext response.serialized := by
  let monitored := RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
    (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
    (fun state : (ModelState × Receipt) × Obs => state.1.2) observed
  have raw : (some response, after) ∈ support ((RegistrationNativeRawAdapter.handler RegistrationNativeConcreteCodec.wire monitored
      (.inr (.build handle (application.map TranscriptAuthParts.absSlice)))).run before) := by
    simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
      simulateQ_spec_query, RegistrationNativeRawAdapter.handler, QueryImpl.apply_compose] using called
  have typed := RegistrationNativeTargetRawSuccess.build RegistrationNativeConcreteCodec.wire monitored handle
    (application.map TranscriptAuthParts.absSlice) response before after raw
  let query : RegistrationNativeRawAdapter.TypedSpec.Domain :=
    .inr (.build handle (RegistrationNativeRawAdapter.application (application.map TranscriptAuthParts.absSlice)))
  have first : (.ok (some (response.keyId, response.serialized)), after.1) ∈ support ((observed query).run before.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.query_erase
      (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
      (fun state : (ModelState × Receipt) × Obs => state.1.2) observed query before, support_map]
    exact ⟨(.ok (some (response.keyId, response.serialized)), after), typed, rfl⟩
  have erased : (.ok (some (response.keyId, response.serialized)), after.1.1) ∈ support ((actualTyped query).run before.1.1) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observed_erase
      configuration created credential selected pairs publicKey challenge candidate exposed query before.1, support_map]
    exact ⟨(.ok (some (response.keyId, response.serialized)), after.1), first, rfl⟩
  obtain ⟨_inv, _descriptors, store, render, covered, _referenced, restored⟩ := prior
  exact typed_build_ciphertext configuration created credential selected pairs publicKey challenge candidate exposed handle
    (RegistrationNativeRawAdapter.application (application.map TranscriptAuthParts.absSlice))
    response.keyId response.serialized before.1.1 after.1.1 render store covered restored erased

#guard_full_output_values low_build_ciphertext includes [typed_build_ciphertext,
  RegistrationNativeTargetRawSuccess.build,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.query_erase,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observed_erase]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.low_build_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.low_build_ciphertext
