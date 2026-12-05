-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBillsInit
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopBills

/-! Public qWork bills for both original START reductions and challenger games: server-to-beacon with zero opposite cells, and beacon-to-server with one. Every actual Ready and Prepared uses its SAME source runtime; original challenge/tester and sampler costs remain explicit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (handleClient)
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance (sourceRuntime)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness (HPoint tposAt candsAt)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWork (qWork)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session LiveRespects)

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error Value : Type} {base : OracleSpec I}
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
variable {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
variable (index : Fin (budget.accept + budget.finish))
variable (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (previous : P)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
variable (qRead : Nat) (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
include respects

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

open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (clientObserver observed clientWork hiddenCands sampleContext parentAddress)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness (spanAt)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopAt)

theorem server_start_reduction_queries (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (selector : HPoint n source P KemSK Value → Bool) :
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
          (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)) := by
  let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
  have bill := RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le configuration caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound bounds previous qRead adversary respects index target ready prepared
  change RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientBill cfg target index bounds previous ready adversary ≤
    qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps at bill
  have old := RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_reduction_queries
    cfg target index bounds previous ready adversary .serverToBeacon 0 qRead respects filter guess winning selector
  refine ⟨?_, old.2⟩
  intro forTester
  exact ⟨(old.1 forTester).1, (old.1 forTester).2.mono (by omega)⟩

theorem server_start_challenger_queries (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (selector : HPoint n source P KemSK Value → Bool) (forTester : Bool) :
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
      (((64 + 76 * 0) + 76) + (76 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) := by
  let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
  have bill := RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le configuration caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound bounds previous qRead adversary respects index target ready prepared
  change RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientBill cfg target index bounds previous ready adversary ≤
    qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps at bill
  have old := RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_challenger_queries
    cfg target index bounds previous ready adversary .serverToBeacon 0 filter guess winning selector forTester
  exact ⟨old.1.mono (by omega), old.2.1.mono (by omega), old.2.2.1.mono (by omega),
    old.2.2.2.1.mono (by omega), old.2.2.2.2.mono (by omega)⟩

theorem beacon_start_reduction_queries (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (selector : HPoint n source P KemSK Value → Bool) :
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
          (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)) := by
  let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
  have bill := RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le configuration caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound bounds previous qRead adversary respects index target ready prepared
  change RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientBill cfg target index bounds previous ready adversary ≤
    qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps at bill
  have old := RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_reduction_queries
    cfg target index bounds previous ready adversary .beaconToServer 1 qRead respects filter guess winning selector
  refine ⟨?_, old.2⟩
  intro forTester
  exact ⟨(old.1 forTester).1, (old.1 forTester).2.mono (by omega)⟩

theorem beacon_start_challenger_queries (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (selector : HPoint n source P KemSK Value → Bool) (forTester : Bool) :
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
      (((64 + 76 * 1) + 76) + (76 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) := by
  let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
  have bill := RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le configuration caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound bounds previous qRead adversary respects index target ready prepared
  change RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientBill cfg target index bounds previous ready adversary ≤
    qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps at bill
  have old := RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_challenger_queries
    cfg target index bounds previous ready adversary .beaconToServer 1 filter guess winning selector forTester
  exact ⟨old.1.mono (by omega), old.2.1.mono (by omega), old.2.2.1.mono (by omega),
    old.2.2.2.1.mono (by omega), old.2.2.2.2.mono (by omega)⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.server_start_reduction_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.server_start_reduction_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.server_start_reduction_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_reduction_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.server_start_challenger_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.server_start_challenger_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.server_start_challenger_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_challenger_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.beacon_start_reduction_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.beacon_start_reduction_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.beacon_start_reduction_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_reduction_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.beacon_start_challenger_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.beacon_start_challenger_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.beacon_start_challenger_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_challenger_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le]
