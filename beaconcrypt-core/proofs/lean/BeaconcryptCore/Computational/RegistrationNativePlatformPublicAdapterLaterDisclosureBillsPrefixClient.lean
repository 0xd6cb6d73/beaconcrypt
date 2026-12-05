-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixTemplate
/-! The actual configured ordinal-indexed archival FamilySpec client has its operational uniform count from the checked source AST and the original individual primitive/platform contracts. Its concrete source specialization discharges the first-program total from the original public budget. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhKemIndCca
open RegistrationNativePlatformPublicExternalCaps (Caps)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
variable {R Error : Type}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (allocation : ∀ before capacity, configuration.allocateJoin before capacity = configuration.reserveFrame capacity.val)
    (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat)
    (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (registrationBound : ∀ previous, (configuration.reserveRegistration.run previous).IsTotalQueryBound caps.registration)
    (peerBound : ∀ previous, (configuration.reservePeer.run previous).IsTotalQueryBound caps.peer)
    (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
    (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
include allocation signing registrationBound peerBound bytesBound packetsBound keygenBound encapBound functional in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual indexed family query has its internally derived source fee, regardless of the private ordinal, exposure choice or native/provider state. -/
theorem prefix_indexed_query_coins
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := source)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.family setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther configuration created credential)
      selected pairs publicKey challenge selectedAccept query).run before).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsCoin (PrefixTemplateCost qSign caps qKeygen qEncap query) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.family
  exact RegistrationNativePlatformPublicAdapterLiveFsClientResourceSimulation.weighted_count_run
    (PrefixWordCost qSign caps qKeygen qEncap) _ _ _ _
    (prefix_indexed_query_fee qSign caps qKeygen qEncap setup checks query)
    (prefix_query_coins configuration allocation qSign caps qKeygen qEncap signing registrationBound peerBound bytesBound packetsBound
      keygenBound encapBound functional created credential selected pairs publicKey challenge
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed selectedAccept query)) before
include allocation signing registrationBound peerBound bytesBound packetsBound keygenBound encapBound functional in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal actual template client has its operational FamilySpec uniform allowance from its source AST counts and original individual sampler contracts. -/
theorem prefix_template_client_coins
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) (past : Archive)
    (first : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (cap : Nat) (firstBound : first.IsTotalQueryBound cap) (postCaps : Fin 3 → Nat)
    (postBound : ∀ result reveal, RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects postCaps (after result reveal)) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.client setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther configuration created credential)
      selected pairs publicKey challenge selectedAccept (pure before) created past first after).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsCoin
      (PrefixCallbackFee qSign caps qKeygen qEncap * cap +
        RegistrationNativePlatformPublicAdapterArchivalPostBounds.uniformBill false postCaps) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.client,
    PqxdhCorrelatedExtractFamily.coins, liftComp_pure, pure_bind, isQueryBoundP_map_iff]
  exact RegistrationNativePlatformPublicAdapterLiveFsClientResourceSimulation.weighted_count_run
    (PrefixTemplateCost qSign caps qKeygen qEncap) _ _ _ _
    (prefix_template_fee qSign caps qKeygen qEncap created before.1.1 past first after cap firstBound postCaps postBound)
    (prefix_indexed_query_coins configuration allocation qSign caps qKeygen qEncap signing registrationBound peerBound bytesBound packetsBound
      keygenBound encapBound functional created credential selected pairs publicKey challenge selectedAccept) before
include allocation signing registrationBound peerBound bytesBound packetsBound keygenBound encapBound functional in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The exact actual archival source prefix has its FamilySpec uniform count from the original public and post budgets, with no caller callback, source-execution or whole-client bill premise. -/
theorem prefix_source_client_coins
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (budget : PqxdhDeploymentInterface.Budget)
    (publicRespects : ∀ observation, RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first observation))
    (postCaps : Fin 3 → Nat)
    (postRespects : ∀ observation result reveal,
      RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects postCaps (after observation result reveal))
    (initial : RegistrationNativeExperiment.Initial n KemSK source) (previous : P) (past : Archive)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (selectedAccept : Nat) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.client setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther configuration initial.created initial.credential)
      selected pairs publicKey challenge selectedAccept
      (pure (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold
        (RegistrationNativeKemServerState.project initial.state, previous))) initial.created past
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)
      (after initial.public)).IsQueryBoundP PqxdhCorrelatedExtractQueryBounds.IsCoin
      (PrefixCallbackFee qSign caps qKeygen qEncap * PrefixLowCount bounds budget +
        RegistrationNativePlatformPublicAdapterArchivalPostBounds.uniformBill false postCaps) :=
  prefix_template_client_coins configuration allocation qSign caps qKeygen qEncap signing registrationBound peerBound bytesBound packetsBound
    keygenBound encapBound functional initial.created initial.credential selected pairs publicKey challenge selectedAccept _ past _ _
    (PrefixLowCount bounds budget) (prefix_first_total setup bounds mode first budget publicRespects initial) postCaps (postRespects initial.public)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_indexed_query_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_indexed_query_coins
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_template_client_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_template_client_coins
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_source_client_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_source_client_coins
