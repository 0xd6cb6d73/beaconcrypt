-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBillsStart
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHopResources

/-! Public qWork bills for the original fixed-lineage reductions and all five challenger games, for every direction, reached context/start and cell index at every SAME Ready and Prepared source runtime. The conditional prior/parent cost remains separate from the outer World draws and physical/preparation prefix. -/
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

private theorem five_budget_mono {a b c d e : ProbComp Bool} (Q lo hi : Nat) (cap : lo ≤ hi)
    (bounded : a.IsTotalQueryBound (Q + lo) ∧ b.IsTotalQueryBound (Q + (64 + lo)) ∧
      c.IsTotalQueryBound (64 + (Q + lo)) ∧ d.IsTotalQueryBound (Q + (64 + (64 + lo))) ∧
      e.IsTotalQueryBound (Q + (76 + lo))) :
    a.IsTotalQueryBound (Q + hi) ∧ b.IsTotalQueryBound (Q + (64 + hi)) ∧
      c.IsTotalQueryBound (64 + (Q + hi)) ∧ d.IsTotalQueryBound (Q + (64 + (64 + hi))) ∧
      e.IsTotalQueryBound (Q + (76 + hi)) := by
  rcases bounded with ⟨first, second, third, fourth, fifth⟩
  exact ⟨first.mono (by omega), second.mono (by omega), third.mono (by omega),
    fourth.mono (by omega), fifth.mono (by omega)⟩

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
open RegistrationNativePlatformPublicAdapterLiveFsLineageHop (fixedObserver fixedObserved)
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (Context)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (sampleCells candsOf)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness (spanAt)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopAt)

theorem fixed_reduction_queries (direction : Direction) (context : Context) (start : RootOutput) (j : Nat)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool) :
    let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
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
        (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)) := by
  let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
  have bill := RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le configuration caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound bounds previous qRead adversary respects index target ready prepared
  change RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientBill cfg target index bounds previous ready adversary ≤
    qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps at bill
  have old := RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixed_reduction_queries
    cfg target index bounds previous ready adversary direction context start j qRead respects filter guess winning
  refine ⟨?_, old.2⟩
  intro forTester
  exact ⟨(old.1 forTester).1, (old.1 forTester).2.mono (by omega)⟩

theorem fixed_challenger_queries (direction : Direction) (context : Context) (start : RootOutput) (j : Nat)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool) (forTester : Bool) :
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
      (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.address cfg.setup.source start j) observe).IsTotalQueryBound ((76 * j + 76) + (76 + qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps)) := by
  let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
  have bill := RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le configuration caps allocation qGenerate qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound bounds previous qRead adversary respects index target ready prepared
  change RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientBill cfg target index bounds previous ready adversary ≤
    qWork bounds budget qRead qGenerate qSign qKeygen qEncap caps at bill
  have old := RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixed_challenger_queries
    cfg target index bounds previous ready adversary direction context start j filter guess winning forTester
  exact five_budget_mono (76 * j + 76) _ _ bill old

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.fixed_reduction_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.fixed_reduction_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.fixed_reduction_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixed_reduction_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.fixed_challenger_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.fixed_challenger_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills.fixed_challenger_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixed_challenger_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.clientBill_le]
