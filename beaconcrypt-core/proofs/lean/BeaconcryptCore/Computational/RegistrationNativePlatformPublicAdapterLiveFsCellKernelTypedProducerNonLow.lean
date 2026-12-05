-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptAppend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
/-! The actual successful Accept updates the private reference roster and native Server together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow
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


local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)


omit material platformOps ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
/-- A monitored execution that adds no receipt also adds no producer record. -/
theorem carry_same {Value : Type} (before : WordState × List Entry) (result : Value × (WordState × List Entry))
    (execution : ProbComp (Value × WordState))
    (same : ∀ actual ∈ support execution, actual.2.2.retained = before.1.2.retained)
    (called : result ∈ support ((fun actual => (actual.1, (actual.2, before.2 ++
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions before.1.1.1.1.1.parsedAccepts before.1.2 actual.2.2))) <$> execution)) :
    result.2.2 = before.2 := by
  obtain ⟨actual, reached, eq⟩ := mem_support_map_peel _ _ called
  subst result
  simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.additions, same actual reached]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual Get and public post paths never create a producer stamp. -/
theorem nonlow_same (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Get (n := n) (source := source) +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post).Domain) (before : WordState × List Entry)
    (result : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Get (n := n) (source := source) +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post).Range query × (WordState × List Entry))
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.service configuration created credential selected pairs publicKey challenge candidate exposed (.inl (.inr query))).run before)) :
    result.2.2 = before.2 := by
  apply carry_same before result _ ?_ called
  intro actual reached
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptQuiet.program_same modelService
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks (.inl (.inr query))) before.1 actual
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedNonLowHistory.nonlow_quiet (setup := setup) (checks := checks) query) reached

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- An actual optional KEM reveal never creates a producer stamp. -/
theorem reveal_same (handle : Nat) (before : WordState × List Entry) (result : Option KemSK × (WordState × List Entry))
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.service configuration created credential selected pairs publicKey challenge candidate exposed (.inr handle)).run before)) :
    result.2.2 = before.2 := by
  apply carry_same before result _ ?_ called
  intro actual reached
  apply RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptQuiet.program_same modelService
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks (.inr handle)) before.1 actual ?_ reached
  simp [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet.Quiet]

#guard_full_output_values nonlow_same includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptQuiet.program_same, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelIndexedNonLowHistory.nonlow_quiet]
#guard_full_output_values reveal_same includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelReceiptQuiet.program_same]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow.carry_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow.carry_same
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow.nonlow_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow.nonlow_same
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow.reveal_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow.reveal_same
