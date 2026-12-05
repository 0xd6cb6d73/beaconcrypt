-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBudget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedNonLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedInvariant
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerDynamicBudget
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
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (selectedAccept : Nat)
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
local notation "modelService" query => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate
  (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac) (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query)
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The existing active Low budget bounds the actual full chronological root-read history, including repeated coordinates. -/
theorem program_bound {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP (RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active (n := n) (source := source) (KemSK := KemSK)) cap)
    (before : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (result : Value × (ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State))
    (called : result ∈ support ((simulateQ (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation (modelService query))
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)) work).run before)) :
    result.2.1.1.2.2.length ≤ before.1.1.2.2.length + cap := by
  let cost := fun query : (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).Domain =>
    if RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active query then 1 else 0
  have bound0 : result.2.1.1.2.2.length ≤ before.1.1.2.2.length + (0 + cap) := by
    apply RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.counted
      (fun query => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation (modelService query))
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)) cost
      (by intro query; dsimp [cost]; split <;> omega)
      (fun k (state : ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) => state.1.1.2.2.length ≤ before.1.1.2.2.length + k)
      (by intro k d state h; omega) ?_ work cap ?_ 0 before (by simp) result called
    · intro query k state prior actual reached
      have one := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBudget.program_bound setup ambient selected pairs publicKey challenge candidate
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query)
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query) (cost query)
        (RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.word_roots (n := n) (source := source) (E := E) setup checks query)
        state actual reached
      omega
    · simpa [cost] using bounded
  simpa only [Nat.zero_add] using bound0

#guard_full_output_values program_bound includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBudget.program_bound, RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.word_roots]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerDynamicBudget
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerDynamicBudget.program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerDynamicBudget.program_bound
