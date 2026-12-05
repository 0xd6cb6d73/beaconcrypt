-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsProgramEffect
import BeaconcryptCore.Computational.RegistrationNativePlatformGatedNativeRecordBounds
import BeaconcryptCore.Computational.CborRawRecordLiftBounds
/-! The actual first gated archival program combines its internally derived World effect counts with the original record counts into every CTX category bill. The CBOR client and record schedule preserve the bill through their actual handlers. -/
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
open PqxdhRecordLiftInterface (WorldSpec EffectKind)
open PqxdhRecordLiftCtxProtocolBounds (BudgetKind categoryCost)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_indicator weighted_add)
open PqxdhRecordLiftCtxBills (worldBill effectBill)
open PqxdhRecordLiftBudget (RecordKind WorldRecord WorldEffect)
variable {n : Nat} {X : Type}
private theorem combine_world (work : OracleComp (WorldSpec n) X) (kind : BudgetKind)
    (effects : EffectKind → Nat) (records : RecordKind → Nat)
    (effectCounts : ∀ selected, work.IsQueryBoundP (WorldEffect selected) (effects selected))
    (recordCounts : ∀ selected, work.IsQueryBoundP (WorldRecord selected) (records selected)) :
    Weighted (worldBill kind) work
      (effectBill kind .coin * effects .coin + effectBill kind .hash * effects .hash +
        effectBill kind .administrative * effects .administrative +
        PqxdhRecordLiftCtxProgramBounds.operationBill kind .send * records .send +
        PqxdhRecordLiftCtxProgramBounds.operationBill kind .raw * records .raw) := by
  have effect := fun selected : EffectKind => weighted_indicator (WorldEffect selected)
    (effectBill kind selected) work _ (effectCounts selected)
  have record := fun selected : RecordKind => weighted_indicator (WorldRecord selected)
    (PqxdhRecordLiftCtxProgramBounds.operationBill kind selected) work _ (recordCounts selected)
  have joint := weighted_add _ _ work _ _ (weighted_add _ _ work _ _ (weighted_add _ _ work _ _
    (weighted_add _ _ work _ _ (effect .coin) (effect .hash)) (effect .administrative)) (record .send)) (record .raw)
  rw [PqxdhRecordLiftCtxBills.worldBill_split]
  exact joint
private theorem schedule_world {EValue Value : Type}
    (work : OracleComp (WorldSpec n) (RegistrationNativeEntropyRun.Outcome EValue Value))
    (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (control : PqxdhRecordLiftProtocol.Control n) (kind : BudgetKind) (cap : Nat)
    (bounded : Weighted (worldBill kind) work cap) :
    Weighted (categoryCost kind) (PqxdhRecordLiftProtocol.schedule decode route
      (RegistrationNativeRecordPackage.client work) control) cap := by
  unfold PqxdhRecordLiftProtocol.schedule
  refine PqxdhRecordLiftCtxProgramBounds.weighted_run (worldBill kind) (categoryCost kind)
    (PqxdhRecordLiftProtocol.handler decode route) _ cap control ?_
    (fun query current => PqxdhRecordLiftCtxBills.handler_categories kind decode route query current)
  unfold RegistrationNativeRecordPackage.client
  apply CborRawRecordLiftBounds.client_weighted
  exact (isQueryBound_map_iff _ _ _ _ _).mpr bounded
/-- The first gated program's CTX bill combines its actual operational effects and original record allowances, before separate startup, KEM preparation and post work. -/
def gatedBill (budget : PqxdhDeploymentInterface.Budget) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat) (kind : BudgetKind) : Nat :=
  effectBill kind .coin * RegistrationNativePlatformGatedNativeEffectBounds.effectBudget budget bounds
      (LedgerEffect qKeygen qPacket qRegistration qEncap qPeer qSign qBytes) qBytes .coin +
  effectBill kind .hash * RegistrationNativePlatformGatedNativeEffectBounds.effectBudget budget bounds
      (LedgerEffect qKeygen qPacket qRegistration qEncap qPeer qSign qBytes) qBytes .hash +
  effectBill kind .administrative * RegistrationNativePlatformGatedNativeEffectBounds.effectBudget budget bounds
      (LedgerEffect qKeygen qPacket qRegistration qEncap qPeer qSign qBytes) qBytes .administrative +
  PqxdhRecordLiftCtxProgramBounds.operationBill kind .send * budget.sends +
  PqxdhRecordLiftCtxProgramBounds.operationBill kind .raw * budget.receives
variable {I KemSK P E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound qPacket)
    (originalSigning : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (registrationBound : ∀ previous, (configuration.reserveRegistration.run previous).IsTotalQueryBound qRegistration)
    (peerBound : ∀ previous, (configuration.reservePeer.run previous).IsTotalQueryBound qPeer)
    (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound qBytes)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
variable {Value : Type}
include allocation keygenBound packetsBound originalSigning encapBound registrationBound peerBound bytesBound functional in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete actual first gated program has every World CTX category bill derived internally from original public boundedness and narrow primitive/sampler contracts. -/
theorem program_world_billed (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects .P budget work)
    (hidden : Bool) (initial : RegistrationNativeExperiment.Initial n KemSK source) (previous : P)
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (kind : BudgetKind) :
    Weighted (worldBill kind) (RegistrationNativePlatformGatedNativeEntropy.program
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envOf configuration hidden initial selectedAccept selected prepared)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA configuration.reserveFrame)
      setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds .P (RegistrationNativePlatformPublicAdapterInterface.compile .P work)
      initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial))
      (gatedBill budget bounds qKeygen qPacket qRegistration qEncap qPeer qSign qBytes kind) := by
  refine combine_world _ kind
    (RegistrationNativePlatformGatedNativeEffectBounds.effectBudget budget bounds
      (LedgerEffect qKeygen qPacket qRegistration qEncap qPeer qSign qBytes) qBytes)
    (PqxdhRecordLiftBudget.recordBudget budget) ?_ ?_
  · intro selectedKind
    exact program_effect (configuration := configuration) (allocation := allocation)
      (qKeygen := qKeygen) (qPacket := qPacket) (qRegistration := qRegistration) (qEncap := qEncap)
      (qPeer := qPeer) (qSign := qSign) (qBytes := qBytes) (keygenBound := keygenBound)
      (packetsBound := packetsBound) (originalSigning := originalSigning) (encapBound := encapBound)
      (registrationBound := registrationBound) (peerBound := peerBound) (bytesBound := bytesBound)
      (functional := functional) bounds budget work bounded hidden initial previous selectedAccept selected prepared selectedKind
  · intro selectedKind
    exact RegistrationNativePlatformGatedNativeRecordBounds.program _ _ setup.source.crypto _
      initial.public.serverKeyId bounds .P budget _
      (RegistrationNativePlatformPublicAdapterInterface.compile_bound .P budget work bounded)
      initial.created _ selectedKind
include allocation keygenBound packetsBound originalSigning encapBound registrationBound peerBound bytesBound functional in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual first gated program's encoded record client and complete record schedule have the internally derived CTX bill, for every decoder, route and incoming control state. -/
theorem program_billed (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects .P budget work)
    (hidden : Bool) (initial : RegistrationNativeExperiment.Initial n KemSK source) (previous : P)
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (control : PqxdhRecordLiftProtocol.Control n) (kind : BudgetKind) :
    Weighted (categoryCost kind) (PqxdhRecordLiftProtocol.schedule decode route
      (RegistrationNativeRecordPackage.client (RegistrationNativePlatformGatedNativeEntropy.program
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envOf configuration hidden initial selectedAccept selected prepared)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA configuration.reserveFrame)
      setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds .P (RegistrationNativePlatformPublicAdapterInterface.compile .P work)
      initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial))) control)
      (gatedBill budget bounds qKeygen qPacket qRegistration qEncap qPeer qSign qBytes kind) := by
  exact schedule_world _ decode route control kind _
    (program_world_billed (configuration := configuration) (allocation := allocation)
      (qKeygen := qKeygen) (qPacket := qPacket) (qRegistration := qRegistration) (qEncap := qEncap)
      (qPeer := qPeer) (qSign := qSign) (qBytes := qBytes) (keygenBound := keygenBound)
      (packetsBound := packetsBound) (originalSigning := originalSigning) (encapBound := encapBound)
      (registrationBound := registrationBound) (peerBound := peerBound) (bytesBound := bytesBound)
      (functional := functional) bounds budget work bounded hidden initial previous selectedAccept selected prepared kind)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.gatedBill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.gatedBill
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.program_world_billed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.program_world_billed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.program_billed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.program_billed
