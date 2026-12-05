-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResourcesCtx
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills

/-! The exact supplied-Ready handle and hop component of the public resource certificate. Every root index and SAME Ready/Prepared uses the original source runtime and public qWork cap. INIT, both literal START cases, every valid fixed-lineage cell and every original candidate tester retain the accepted F32a bills. No generation call or generation premise is introduced into this component. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session Direction LiveRespects depthBound)
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance (sourceRuntime)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (handleClient)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness (HPoint tposAt candsAt spanAt)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWork (qWork)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsInitialCell (initObserver coreWork)
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (Context clientObserver observed clientWork hiddenCands sampleContext parentAddress)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopAt)
open RegistrationNativePlatformPublicAdapterLiveFsLineageHop (fixedObserver fixedObserved)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (sampleCells candsOf)

variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)

variable (previous : P)

def HandleResources (qRead qGenerate qSign qKeygen qEncap : Nat)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps) (target : Session budget) (winning : Bool) : Prop :=
  ∀ (index : Fin (budget.accept + budget.finish))
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK),
    ((handleClient (sourceRuntime configuration ready.initial.created ready.initial.credential target prepared)
      index.val target bounds previous ready adversary).IsTotalQueryBound
      (qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) ∧
    (∀ (selector : HPoint n source P KemSK Value → Bool),
      let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
      (∀ forTester, let observe := (initObserver cfg target index bounds previous ready adversary
          filter guess winning selector forTester)
        (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32 observe).IsQueryBoundP
          IsHmacChallengeQuery 2 ∧
        (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32 observe).IsQueryBoundP
          PqxdhFullSecretInputKdf.IsHmacUniformQuery
            (32 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) ∧
      (∀ context child point, point ∈ support
        (RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.continuation
          (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.observed cfg.setup.source CellService.coins
            (coreWork cfg target index bounds previous ready adversary) (stopAt target index)) context child) →
        (RawCtxFullPreimageTester.evaluate child (candsAt budget target index point.1)).IsTotalQueryBound
          (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead))) ∧
    (∀ (selector : HPoint n source P KemSK Value → Bool) (forTester : Bool),
      let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
      let observe := (initObserver cfg target index bounds previous ready adversary filter guess winning selector forTester)
      (extractRealGame cfg.setup.hmac PqxdhServerAuthKeySchedule.uniform32
        (fullExtractReduction cfg.setup.hmac .initial observe)).IsTotalQueryBound
          (32 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps) ∧
      (extractUniformGame PqxdhServerAuthKeySchedule.uniform32
        (fullExtractReduction cfg.setup.hmac .initial observe)).IsTotalQueryBound
          (32 + (64 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) ∧
      (hmacPrfRealGame cfg.setup.hmac (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32 observe)).IsTotalQueryBound
          (64 + (32 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) ∧
      (hmacPrfRandomGame (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32 observe)).IsTotalQueryBound
          (32 + (64 + (64 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps))) ∧
      (independentFullGame PqxdhServerAuthKeySchedule.uniform32 observe).IsTotalQueryBound
          (32 + (76 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps))) ∧
    (∀ (selector : HPoint n source P KemSK Value → Bool),
      let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
      (∀ forTester, let observe := (clientObserver cfg target index bounds previous ready adversary
          .serverToBeacon filter guess winning selector forTester)
        (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint (sampleContext 0) parentAddress)
          observe).IsQueryBoundP IsHmacChallengeQuery 2 ∧
        (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint (sampleContext 0) parentAddress)
          observe).IsQueryBoundP PqxdhFullSecretInputKdf.IsHmacUniformQuery
            (((64 + 76 * 0) + 76) + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) ∧
      (∀ context child point, point ∈ support (observed cfg.setup.source .serverToBeacon CellService.coins
        (clientWork cfg target index bounds previous ready adversary) (stopAt target index) context child) →
        (RawCtxFullPreimageTester.evaluate child (hiddenCands .serverToBeacon
          (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
          (fun point => candsAt budget target index point.1) point)).IsTotalQueryBound
            (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead))) ∧
    (∀ (selector : HPoint n source P KemSK Value → Bool) (forTester : Bool),
      let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
      let observe := (clientObserver cfg target index bounds previous ready adversary
        .serverToBeacon filter guess winning selector forTester)
      let joint := RawCtxSelectedParentSecrecy.joint (sampleContext 0) parentAddress
      (extractRealGame cfg.setup.hmac joint (fullExtractReduction cfg.setup.hmac .ratchet observe)).IsTotalQueryBound
        (((64 + 76 * 0) + 76) + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps) ∧
      (extractUniformGame joint (fullExtractReduction cfg.setup.hmac .ratchet observe)).IsTotalQueryBound
        (((64 + 76 * 0) + 76) + (64 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) ∧
      (hmacPrfRealGame cfg.setup.hmac (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
        (64 + (((64 + 76 * 0) + 76) + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) ∧
      (hmacPrfRandomGame (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
        (((64 + 76 * 0) + 76) + (64 + (64 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps))) ∧
      (RawCtxSelectedParentSecrecy.random (sampleContext 0) parentAddress observe).IsTotalQueryBound
        (((64 + 76 * 0) + 76) + (76 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps))) ∧
    (∀ (selector : HPoint n source P KemSK Value → Bool),
      let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
      (∀ forTester, let observe := (clientObserver cfg target index bounds previous ready adversary
          .beaconToServer filter guess winning selector forTester)
        (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint (sampleContext 1) parentAddress)
          observe).IsQueryBoundP IsHmacChallengeQuery 2 ∧
        (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint (sampleContext 1) parentAddress)
          observe).IsQueryBoundP PqxdhFullSecretInputKdf.IsHmacUniformQuery
            (((64 + 76 * 1) + 76) + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) ∧
      (∀ context child point, point ∈ support (observed cfg.setup.source .beaconToServer CellService.coins
        (clientWork cfg target index bounds previous ready adversary) (stopAt target index) context child) →
        (RawCtxFullPreimageTester.evaluate child (hiddenCands .beaconToServer
          (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
          (fun point => candsAt budget target index point.1) point)).IsTotalQueryBound
            (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead))) ∧
    (∀ (selector : HPoint n source P KemSK Value → Bool) (forTester : Bool),
      let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
      let observe := (clientObserver cfg target index bounds previous ready adversary
        .beaconToServer filter guess winning selector forTester)
      let joint := RawCtxSelectedParentSecrecy.joint (sampleContext 1) parentAddress
      (extractRealGame cfg.setup.hmac joint (fullExtractReduction cfg.setup.hmac .ratchet observe)).IsTotalQueryBound
        (((64 + 76 * 1) + 76) + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps) ∧
      (extractUniformGame joint (fullExtractReduction cfg.setup.hmac .ratchet observe)).IsTotalQueryBound
        (((64 + 76 * 1) + 76) + (64 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) ∧
      (hmacPrfRealGame cfg.setup.hmac (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
        (64 + (((64 + 76 * 1) + 76) + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) ∧
      (hmacPrfRandomGame (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
        (((64 + 76 * 1) + 76) + (64 + (64 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps))) ∧
      (RawCtxSelectedParentSecrecy.random (sampleContext 1) parentAddress observe).IsTotalQueryBound
        (((64 + 76 * 1) + 76) + (76 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps))) ∧
    (∀ (direction : Direction) (j : Nat), j + 1 < depthBound budget →
      ∀ (context : Context) (start : RootOutput),
        (let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
        (∀ forTester,
          let observe := fixedObserver cfg target index bounds previous ready adversary direction context start j
            filter guess winning forTester
          (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint (sampleCells j)
            (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.address cfg.setup.source start j)) observe).IsQueryBoundP IsHmacChallengeQuery 2 ∧
          (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint (sampleCells j)
            (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.address cfg.setup.source start j)) observe).IsQueryBoundP PqxdhFullSecretInputKdf.IsHmacUniformQuery
              ((76 * j + 76) + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) ∧
        (∀ entry child point, point ∈ support
          (fixedObserved cfg target index bounds previous ready adversary direction context start j entry child) →
          (RawCtxFullPreimageTester.evaluate child
            (candsOf j (fun point => spanAt cfg.setup.source.crypto budget target index direction point.1)
              (fun point => candsAt budget target index point.1) point)).IsTotalQueryBound
            (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead))) ∧
        (∀ forTester : Bool,
          let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
          let observe := fixedObserver cfg target index bounds previous ready adversary direction context start j
            filter guess winning forTester
          let joint := RawCtxSelectedParentSecrecy.joint (sampleCells j)
            (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.address cfg.setup.source start j)
          (extractRealGame cfg.setup.hmac joint (fullExtractReduction cfg.setup.hmac .ratchet observe)).IsTotalQueryBound
            ((76 * j + 76) + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps) ∧
          (extractUniformGame joint (fullExtractReduction cfg.setup.hmac .ratchet observe)).IsTotalQueryBound
            ((76 * j + 76) + (64 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) ∧
          (hmacPrfRealGame cfg.setup.hmac (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
            (64 + ((76 * j + 76) + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) ∧
          (hmacPrfRandomGame (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
            ((76 * j + 76) + (64 + (64 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps))) ∧
          (RawCtxSelectedParentSecrecy.random (sampleCells j)
            (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.address cfg.setup.source start j) observe).IsTotalQueryBound ((76 * j + 76) + (76 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)))) ∧
    (∀ (other : QueryImpl unifSpec ProbComp) (world : CellService.World) (stop : Direction → Nat)
        (point : HPoint n source P KemSK Value)
        (_supported : point ∈ support (simulateQ (CellService.impl setup.source world stop + other)
          (handleClient (sourceRuntime configuration ready.initial.created ready.initial.credential target prepared)
            index.val target bounds previous ready adversary))),
      (candsAt budget target index point).length ≤ RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)

variable (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
variable (allocation : ∀ buffer capacity, configuration.allocateJoin buffer capacity = configuration.reserveFrame capacity.val)
variable (qGenerate qSign qKeygen qEncap : Nat)
variable (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
variable (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
variable (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
  (setup.kem.encaps key)).IsTotalQueryBound qEncap)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
variable (registrationBound : ∀ previous, (configuration.reserveRegistration.run previous).IsTotalQueryBound caps.registration)
variable (peerBound : ∀ previous, (configuration.reservePeer.run previous).IsTotalQueryBound caps.peer)
variable (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
variable (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet)
include allocation signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound

theorem handle_resources (qRead : Nat)
    (bounded : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (target : Session budget) (winning : Bool) :
    HandleResources (n := n) configuration bounds adversary budget filter guess previous
      qRead qGenerate qSign qKeygen qEncap caps target winning := by
  intro index ready prepared
  constructor
  · exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.handle_total (n := n) configuration target index ready prepared bounds previous adversary qRead bounded caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound
  constructor
  · intro selector
    exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.init_reduction_queries (n := n) configuration target index ready prepared bounds previous adversary qRead bounded caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound filter guess winning selector
  constructor
  · intro selector forTester
    exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.init_challenger_queries (n := n) configuration target index ready prepared bounds previous adversary qRead bounded caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound filter guess winning selector forTester
  constructor
  · intro selector
    exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.server_start_reduction_queries (n := n) configuration target index ready prepared bounds previous adversary qRead bounded caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound filter guess winning selector
  constructor
  · intro selector forTester
    exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.server_start_challenger_queries (n := n) configuration target index ready prepared bounds previous adversary qRead bounded caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound filter guess winning selector forTester
  constructor
  · intro selector
    exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.beacon_start_reduction_queries (n := n) configuration target index ready prepared bounds previous adversary qRead bounded caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound filter guess winning selector
  constructor
  · intro selector forTester
    exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.beacon_start_challenger_queries (n := n) configuration target index ready prepared bounds previous adversary qRead bounded caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound filter guess winning selector forTester
  constructor
  · intro direction j _depthBound context start
    constructor
    · exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.fixed_reduction_queries (n := n) configuration target index ready prepared bounds previous adversary qRead bounded caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound direction context start j filter guess winning
    · intro forTester
      exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.fixed_challenger_queries (n := n) configuration target index ready prepared bounds previous adversary qRead bounded caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound direction context start j filter guess winning forTester
  intro other world stop point supported
  exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.cands_bound (n := n) configuration target index ready prepared bounds previous adversary qRead bounded other world stop point supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.HandleResources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.HandleResources

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.HandleResources excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.handle_total,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.init_reduction_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.init_challenger_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.server_start_reduction_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.server_start_challenger_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.beacon_start_reduction_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.beacon_start_challenger_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.fixed_reduction_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.fixed_challenger_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.cands_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.handle_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.handle_resources

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.handle_resources includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.handle_total,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.init_reduction_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.init_challenger_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.server_start_reduction_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.server_start_challenger_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.beacon_start_reduction_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.beacon_start_challenger_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.fixed_reduction_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.fixed_challenger_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.cands_bound]
