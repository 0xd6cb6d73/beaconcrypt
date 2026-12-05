-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAll
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrameAll
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildAll
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconCreateBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReframe
/-! Actual adaptive typed callbacks preserve the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedLowHistory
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
/-- Each actual observed indexed Low callback retains the same private invariant, including its actual observation and every source outcome. -/
theorem low_aligned (ordinal : Nat) (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low) (observation : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac before)
    (called : ((reply, observation), after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks (.inl (.inl (ordinal, low))))).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.Aligned setup.hmac after := by
  let unobserved := RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks low
  have erased : (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService) unobserved).run before) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_erase unobserved [], simulateQ_map, StateT.run_map, support_map, Set.mem_image]
    exact ⟨((reply, observation), after), called, rfl⟩
  let typed := simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
    (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter low)
  change (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire) typed)).run before) at erased
  rw [← QueryImpl.simulateQ_compose] at erased
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.program_aligned configuration created credential
    selected pairs publicKey challenge candidate exposed typed before prior (reply, after) erased

#guard_full_output_values low_aligned includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedHistory.program_aligned, RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_erase]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedLowHistory
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedLowHistory.low_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedLowHistory.low_aligned
