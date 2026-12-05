-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow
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
local notation "WordState" => (ModelState × Receipt)



local notation "typedSource" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped configuration created credential selected pairs publicKey challenge candidate exposed

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The private producer sidecar erases to the exact literal observed Low callback, including all replies and source state. -/
theorem low_erase (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : WordState) (past : Obs) (entries : List Entry) :
    (fun result => ((result.1, result.2.1.2), result.2.1.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation (fun state : WordState × Obs => state.1.1.1.1.1.parsedAccepts) (fun state : WordState × Obs => state.1.2) typedSource) (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter low))).run ((before, past), entries) =
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService)
      ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks low)).run past)).run before := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource.low_source configuration created credential selected pairs publicKey challenge candidate exposed]
  have erased := RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.program_erase
    (fun state : WordState × Obs => state.1.1.1.1.1.parsedAccepts) (fun state : WordState × Obs => state.1.2) typedSource
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire) (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter low)) ((before, past), entries)
  have h := congrArg (Functor.map (fun result => ((result.1, result.2.2), result.2.1))) erased
  simp only [Functor.map_map, Prod.map_def, id_eq] at h
  exact h

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- An actual monitored Low callback preserves receipt-position alignment without any caller source law. -/
theorem low_aligned (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : (WordState × Obs) × List Entry) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low)
    (prior : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.Aligned (fun state : WordState × Obs => state.1.2) before)
    (called : (reply, after) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation (fun state : WordState × Obs => state.1.1.1.1.1.parsedAccepts) (fun state : WordState × Obs => state.1.2) typedSource)
      (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter low))).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.Aligned (fun state : WordState × Obs => state.1.2) after :=
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.program_aligned
    configuration created credential selected pairs publicKey challenge candidate exposed _ before (reply, after) prior called

#guard_full_output_values low_erase includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowSource.low_source, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.program_erase]
#guard_full_output_values low_aligned includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.program_aligned]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow.low_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow.low_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow.low_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLow.low_aligned
