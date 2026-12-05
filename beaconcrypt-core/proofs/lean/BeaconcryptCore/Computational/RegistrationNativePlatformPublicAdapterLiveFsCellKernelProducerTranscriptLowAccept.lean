-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptParser
/-! Actual producer allocation and parser-counter stamping refer to the same supported Accept and its complete source state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowAccept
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
/-- An actual successful public raw Accept has the same parsed packet, fresh handle and stamped source ordinal. -/
theorem low_accept_fresh (raw : Slice U8) (handle : Nat)
    (before after : ((ModelState × Receipt) × Obs) × List Entry)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before.1.1)
    (called : (some handle, after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : (ModelState × Receipt) × Obs => state.1.1.1.1.1.parsedAccepts)
        (fun state : (ModelState × Receipt) × Obs => state.1.2) observed)
      (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter (.inl (.inr (.accept raw)))))).run before)) :
    ∃ (packet : registration.InitPacket) (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding),
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = some packet ∧
      binding.handle = handle ∧ binding.context.packet = packet ∧
      after.2 = before.2 ++ [⟨binding, before.1.1.1.1.1.1.parsedAccepts⟩] ∧
      handle = before.1.1.1.1.1.1.server.sessions.length ∧
      after.1.1.1.1.1.1.server.sessions.length = before.1.1.1.1.1.1.server.sessions.length + 1 := by
  simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    simulateQ_spec_query, RegistrationNativeRawAdapter.adapter] at called
  cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
  | none => simp [parsed] at called
  | some packet =>
    simp only [parsed, simulateQ_map, simulateQ_spec_query, StateT.run_map] at called
    obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ called
    have returned : actual.1 = .ok (some handle) := by
      have seen := congrArg Prod.fst same
      cases value : actual.1 <;> simp_all [RegistrationNativeRawAdapter.resultOption]
    have stateEq : actual.2 = after := (congrArg Prod.snd same).symm
    change (actual.1, actual.2) ∈ _ at reached
    rw [returned, stateEq] at reached
    obtain ⟨binding, appended, sameHandle, samePacket, stamped, fresh, length⟩ :=
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAccept.accept_fresh
        configuration created credential selected pairs publicKey challenge candidate exposed packet handle
        before.1.1 after.1.1 before.2 after.2 before.1.2 after.1.2 prior reached
    exact ⟨packet, binding, rfl, sameHandle, samePacket, stamped, fresh, length⟩

#guard_full_output_values low_accept_fresh includes [RegistrationNativeRawAdapter.adapter, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAccept.accept_fresh]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowAccept.low_accept_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLowAccept.low_accept_fresh
