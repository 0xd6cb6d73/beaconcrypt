-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceSimulation
/-! Actual ordinal-indexed archival Word family coins are derived pointwise from original primitive and platform samplers. The fee keeps genuine fallback births and the exposed getter discard without assuming provider room, source success or a caller whole-family bill. Root-family replies remain on their separate challenger ledger. -/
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
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient (LocalSpec)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
/-- The actual native Word fee retains a conservative getter discard per getter and a key-generation allowance per source-counted private birth. -/
noncomputable def PrefixWordCost (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Nat := fun query =>
  RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost qSign caps (32 + qEncap) query +
    if RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.Creates query then qKeygen else 0
private noncomputable def local_fee
    (ambientCost : (Ambient (n := n) (source := source) (E := E)).Domain → Nat) (qKeygen qEncap : Nat)
    (query : (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) : Nat :=
  RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.localCost ambientCost (32 + qEncap) query +
    if RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.Creates query then qKeygen else 0
private theorem ordinary_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (ambientCost : (Ambient (n := n) (source := source) (E := E)).Domain → Nat)
    (ambientBound : ∀ query before, ((ambient query).run before).IsTotalQueryBound (ambientCost query))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (qKeygen qEncap : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (query : (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed query).run before).IsTotalQueryBound
      (local_fee ambientCost qKeygen qEncap query) := by
  rcases query with native | (other | (pool | key))
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff, local_fee,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.localCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.Creates, ite_false, Nat.add_zero] using ambientBound native before.1
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff, local_fee,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.localCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.Creates, ite_false, Nat.add_zero] using ambientBound (.inl (.primitive other)) before.1
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
      RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff]
    have bounded := RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.early_draws setup selected pairs publicKey challenge
      (.inr (.inl pool)) before.2.1 qKeygen qEncap keygenBound encapBound functional
    cases pool <;> simpa only [local_fee, StateT.run, IsTotalQueryBound,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.localCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.Creates,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.earlyCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.ordinaryCost,
      ite_true, ite_false, Nat.zero_add] using bounded
  · refine (RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.mode_encapsulation_draws setup ambient
      selected pairs publicKey key challenge exposed before qEncap encapBound).mono ?_
    simp only [local_fee, RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.localCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.Creates, ite_false, Nat.add_zero]
    cases exposed <;> simp
    split_ifs <;> omega
private theorem root_coin_zero (hmac : PqxdhSecretInputKdf.HmacSha512) (request : agreement.RootKdfRequest)
    (word : RegistrationNativeSecretWord.Word) :
    (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root hmac request word).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsCoin 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root
  split
  · cases word with
    | literal value => simp [RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.prk]
    | atom => simp [RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.prk,
        PqxdhCorrelatedExtractQueryBounds.IsCoin]
  · trivial
private theorem family_step_safe (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
      (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat)
    (ambientBound : ∀ query before, ((ambient query).run before).IsTotalQueryBound
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost qSign caps query))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.family setup ambient selected pairs publicKey challenge exposed query).run before).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsCoin (PrefixWordCost qSign caps qKeygen qEncap query) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.family,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.instrument, StateT.run, isQueryBoundP_map_iff]
  rcases query with native | ((kernel | root) | publicQuery)
  · have bounded := ordinary_safe setup ambient
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost qSign caps) ambientBound
      selected pairs publicKey challenge exposed qKeygen qEncap keygenBound encapBound functional (.inl native) before
    simpa only [RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation, StateT.run,
      PrefixWordCost, RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.Creates, local_fee,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.localCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.Creates,
      ite_false, Nat.add_zero] using PqxdhCorrelatedExtractQueryBounds.coins_uniform _ _ bounded
  · have bounded := ordinary_safe setup ambient
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost qSign caps) ambientBound
      selected pairs publicKey challenge exposed qKeygen qEncap keygenBound encapBound functional (.inr kernel) before
    have births : RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.Creates
        (n := n) (source := source) (E := E) (KemSK := KemSK) (.inr (.inl (.inl kernel))) =
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.Creates
          (n := n) (source := source) (E := E) (KemSK := KemSK) (.inr kernel) := by
      rcases kernel with other | (pool | key)
      · rfl
      · cases pool <;> rfl
      · rfl
    simpa only [RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation, StateT.run,
      PrefixWordCost, RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost, local_fee, births] using
        PqxdhCorrelatedExtractQueryBounds.coins_uniform _ _ bounded
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation, StateT.run,
      isQueryBoundP_map_iff, PrefixWordCost, RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.Creates, ite_false, Nat.add_zero] using
        root_coin_zero setup.hmac root.1 root.2
  · trivial
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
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
/-- Every actual configured archival Word family query has its operational coin fee from original individual source contracts, for arbitrary private state and either ordinal exposure mode. -/
theorem prefix_query_coins
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.family setup
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther configuration created credential)
      selected pairs publicKey challenge exposed query).run before).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsCoin (PrefixWordCost qSign caps qKeygen qEncap query) :=
  family_step_safe setup (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther configuration created credential)
    qSign caps qKeygen qEncap
    (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbientSource.baseOther_draws configuration allocation
      created credential qSign caps signing registrationBound peerBound bytesBound packetsBound)
    selected pairs publicKey challenge exposed keygenBound encapBound functional query before
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixWordCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixWordCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_query_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_query_coins
