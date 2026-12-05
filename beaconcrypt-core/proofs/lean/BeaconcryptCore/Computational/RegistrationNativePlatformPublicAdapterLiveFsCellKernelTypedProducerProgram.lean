-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerProgram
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


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual adaptive typed driver keeps each private producer record at the exact receipt index. -/
theorem program_aligned {Value : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value)
    (before : (ModelState × Receipt) × List Entry) (result : Value × ((ModelState × Receipt) × List Entry))
    (aligned : RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.Aligned Prod.snd before)
    (called : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
        (fun state : ModelState × Receipt => state.1.1.1.1.parsedAccepts) Prod.snd actualTyped) work).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.Aligned Prod.snd result.2 := by
  apply RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.program_aligned _ _ _ work before result aligned ?_ called
  intro query state after reached
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix.program_suffix modelService
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire query)
    state after reached

#guard_full_output_values program_aligned includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptPrefix.program_suffix, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerAligned.program_aligned]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerProgram.program_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerProgram.program_aligned
