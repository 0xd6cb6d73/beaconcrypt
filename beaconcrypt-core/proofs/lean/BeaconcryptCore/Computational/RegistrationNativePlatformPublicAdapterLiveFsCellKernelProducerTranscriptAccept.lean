-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory
/-! Actual producer allocation and parser-counter stamping refer to the same supported Accept and its complete source state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAccept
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
/-- A successful actual observed Accept allocates a fresh handle and stamps that same call's parser counter. -/
theorem accept_fresh (packet : registration.InitPacket) (handle : Nat)
    (before after : ModelState × Receipt) (old new : List Entry) (observation nextObservation : Obs)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before)
    (called : (.ok (some handle), ((after, nextObservation), new)) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2) observed (.inr (.accept packet))).run ((before, observation), old))) :
    ∃ binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding,
      after.2.retained = before.2.retained ++ [binding] ∧ binding.handle = handle ∧
      binding.context.packet = packet ∧ new = old ++ [⟨binding, before.1.1.1.1.parsedAccepts⟩] ∧
      handle = before.1.1.1.1.server.sessions.length ∧
      after.1.1.1.1.server.sessions.length = before.1.1.1.1.server.sessions.length + 1 := by
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
  have actualEq : actual = (.ok (some handle), (after, nextObservation)) := by
    simpa using (congrArg (fun value => (value.1, value.2.1)) same).symm
  subst actual
  have erased : (.ok (some handle), after) ∈ support ((actualTyped (.inr (.accept packet))).run before) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observed_erase
      configuration created credential selected pairs publicKey challenge candidate exposed (.inr (.accept packet)) (before, observation), support_map, Set.mem_image]
    exact ⟨(.ok (some handle), (after, nextObservation)), reached, rfl⟩
  obtain ⟨inv, desc, store, render, covered, refs, native⟩ := prior
  have reached' : (.ok (some handle), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before) := by
    simpa [RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler] using erased
  obtain ⟨binding, next, index, appended, handleEq, packetEq, handleLen, nextRoster, ref, stored, nextReferenced, server⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend.typedAccept_append
      configuration created credential selected pairs publicKey challenge candidate exposed packet handle before after render store
      inv desc refs native reached'
  have beforeLen : before.1.1.1.1.server.sessions.length = store.sessions.length := by
    simp only [native, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, List.length_map]
  have afterLen : after.1.1.1.1.server.sessions.length = store.sessions.length + 1 := by
    simp only [server, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, List.length_map,
      nextRoster, List.length_append, List.length_singleton]
  refine ⟨binding, appended, handleEq, packetEq, ?_, handleLen.trans beforeLen.symm, afterLen.trans (congrArg (· + 1) beforeLen.symm)⟩
  simpa [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions_single _ _ _ _ appended] using congrArg (fun result => result.2.2) same

#guard_full_output_values accept_fresh includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observed_erase, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend.typedAccept_append]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAccept.accept_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAccept.accept_fresh
