-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPreludeBill
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift
/-! The initialized actual archival World bill composes separately checked startup, full KEM preparation, first gated execution and adaptive post work. Its hash component retains the original dc5 firstHash expression and adds exactly the post hash cap. -/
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
open PqxdhDeploymentInterface (Budget FreshBounds)
open PqxdhRecordLiftInterface (WorldSpec)
open PqxdhRecordLiftCtxProtocolBounds (BudgetKind categoryCost)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_bind)
open PqxdhRecordLiftCtxBills (worldBill effectBill)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
/-- The actual first-phase CTX bill, with genuine startup and complete KEM preparation paid separately from the gated native program. -/
def firstBill (budget : Budget) (bounds : FreshBounds)
    (qGenerate qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat) (kind : BudgetKind) : Nat :=
  startupBill qGenerate kind + effectBill kind .coin * (qKeygen + qKeygen * budget.create + qEncap) +
    gatedBill budget bounds qKeygen qPacket qRegistration qEncap qPeer qSign qBytes kind
/-- The complete actual archival World CTX bill adds the original adaptive post caps at every target. -/
def bill (budget : Budget) (bounds : FreshBounds)
    (qGenerate qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat)
    (postCaps : Fin 3 → Nat) (_target : Target budget) (kind : BudgetKind) : Nat :=
  firstBill budget bounds qGenerate qKeygen qPacket qRegistration qEncap qPeer qSign qBytes kind +
    RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill postCaps kind
/-- The complete actual archival bill has precisely the original firstHash coordinates plus the post hash cap. -/
theorem hash_bill (budget : Budget) (bounds : FreshBounds)
    (qGenerate qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat)
    (postCaps : Fin 3 → Nat) (target : Target budget) :
    bill budget bounds qGenerate qKeygen qPacket qRegistration qEncap qPeer qSign qBytes postCaps target .hash =
      firstHash budget + postCaps 2 := by
  simp only [bill, firstBill, startupBill, effectBill, Nat.zero_mul, Nat.add_zero,
    RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill]
  rw [← first_hash_eq_gated]
variable {n : Nat}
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
variable {Out : Type}
variable (bounds : FreshBounds) (budget : Budget)
    (first : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (previous : P) (identityIndex : Nat) (serverKeyId : U64) (qGenerate : Nat)
    (generation : source.generate.IsTotalQueryBound qGenerate) (postCaps : Fin 3 → Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects .P budget (first publication))
    (postBounded : ∀ publication value reveal,
      RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects postCaps (second publication value reveal))
include allocation keygenBound packetsBound originalSigning encapBound registrationBound peerBound bytesBound functional generation bounded postBounded in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every category of the complete actual initialized archival World client is billed internally, including startup failure, full KEM preparation and the adaptive original post continuation. -/
theorem work_with_world_billed (hidden : Bool) (target : Target budget) (kind : BudgetKind) :
    Weighted (worldBill (n := n) kind)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith configuration bounds first second budget previous
        (pure true) identityIndex serverKeyId hidden target)
      (bill budget bounds qGenerate qKeygen qPacket qRegistration qEncap qPeer qSign qBytes postCaps target kind) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith
  simp only [bill, firstBill, Nat.add_assoc]
  apply weighted_bind _ _ _ (startupBill qGenerate kind)
    (effectBill kind .coin * (qKeygen + (qKeygen * budget.create + qEncap)) +
      (gatedBill budget bounds qKeygen qPacket qRegistration qEncap qPeer qSign qBytes kind +
        RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill postCaps kind))
    (startup_world_billed setup source identityIndex serverKeyId qGenerate generation kind)
  intro started
  cases started with
  | none => trivial
  | some initial =>
    apply weighted_bind _ _ _ (effectBill kind .coin * (qKeygen + (qKeygen * budget.create + qEncap)))
      (gatedBill budget bounds qKeygen qPacket qRegistration qEncap qPeer qSign qBytes kind +
        RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill postCaps kind)
      (by simpa only [Nat.add_assoc] using
        prepare_world_billed setup budget.create target.2 qKeygen qEncap keygenBound encapBound kind)
    intro prepared
    have firstBound := program_world_billed (configuration := configuration) (allocation := allocation)
      (qKeygen := qKeygen) (qPacket := qPacket) (qRegistration := qRegistration) (qEncap := qEncap)
      (qPeer := qPeer) (qSign := qSign) (qBytes := qBytes) (keygenBound := keygenBound)
      (packetsBound := packetsBound) (originalSigning := originalSigning) (encapBound := encapBound)
      (registrationBound := registrationBound) (peerBound := peerBound) (bytesBound := bytesBound)
      (functional := functional) bounds budget (first initial.public) (bounded initial.public)
      hidden initial previous target.1.val target.2.val prepared kind
    exact RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.world_bills_of_first _ _
      setup.source.crypto _ initial.public.serverKeyId bounds _ initial.created _ setup.hmac _ postCaps
      (fun value state => postBounded initial.public (.ok value)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA state)) kind _ firstBound
include allocation keygenBound packetsBound originalSigning encapBound registrationBound peerBound bytesBound functional generation bounded postBounded in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete actual hidden or known archival World client's encoded record schedule has its internally derived CTX bill for every original decoder, route and control state. -/
theorem billed_with (hidden : Bool) (target : Target budget)
    (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (control : PqxdhRecordLiftProtocol.Control n) (kind : BudgetKind) :
    Weighted (categoryCost kind) (PqxdhRecordLiftProtocol.schedule decode route
      (RegistrationNativeRecordPackage.client
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith configuration bounds first second budget previous
          (pure true) identityIndex serverKeyId hidden target)) control)
      (bill budget bounds qGenerate qKeygen qPacket qRegistration qEncap qPeer qSign qBytes postCaps target kind) := by
  exact schedule_world _ decode route control kind _
    (work_with_world_billed (configuration := configuration) (allocation := allocation)
      (qKeygen := qKeygen) (qPacket := qPacket) (qRegistration := qRegistration) (qEncap := qEncap)
      (qPeer := qPeer) (qSign := qSign) (qBytes := qBytes) (keygenBound := keygenBound)
      (packetsBound := packetsBound) (originalSigning := originalSigning) (encapBound := encapBound)
      (registrationBound := registrationBound) (peerBound := peerBound) (bytesBound := bytesBound)
      (functional := functional) (bounds := bounds) (budget := budget) (first := first) (second := second)
      (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId)
      (qGenerate := qGenerate) (generation := generation) (postCaps := postCaps)
      (bounded := bounded) (postBounded := postBounded) hidden target kind)
include allocation keygenBound packetsBound originalSigning encapBound registrationBound peerBound bytesBound functional generation bounded postBounded in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The canonical actual archival World client has every scheduled CTX bill derived from its original admissible inputs. -/
theorem billed (target : Target budget)
    (decode : RawCtxReceive.FrameDecoder) (route : RawCtxServerRouting.SenderDecoder)
    (control : PqxdhRecordLiftProtocol.Control n) (kind : BudgetKind) :
    Weighted (categoryCost kind) (PqxdhRecordLiftProtocol.schedule decode route
      (RegistrationNativeRecordPackage.client
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work configuration bounds first second budget previous
          (pure true) identityIndex serverKeyId target)) control)
      (bill budget bounds qGenerate qKeygen qPacket qRegistration qEncap qPeer qSign qBytes postCaps target kind) := by
  exact billed_with (configuration := configuration) (allocation := allocation)
    (qKeygen := qKeygen) (qPacket := qPacket) (qRegistration := qRegistration) (qEncap := qEncap)
    (qPeer := qPeer) (qSign := qSign) (qBytes := qBytes) (keygenBound := keygenBound)
    (packetsBound := packetsBound) (originalSigning := originalSigning) (encapBound := encapBound)
    (registrationBound := registrationBound) (peerBound := peerBound) (bytesBound := bytesBound)
    (functional := functional) (bounds := bounds) (budget := budget) (first := first) (second := second)
    (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId)
    (qGenerate := qGenerate) (generation := generation) (postCaps := postCaps)
    (bounded := bounded) (postBounded := postBounded) true target decode route control kind
include bounded in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The canonical actual initialized archival World client retains the original record budget from original public boundedness alone. -/
theorem records (target : Target budget) :
    PqxdhRecordLiftLaterWorlds.RecordBounded budget (RegistrationNativeRecordPackage.client
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := n) configuration bounds first second budget previous
        (pure true) identityIndex serverKeyId target)) := by
  exact records_with (configuration := configuration) (bounds := bounds) (first := first) (second := second)
    (budget := budget) (previous := previous) (ensureInit := pure true) (identityIndex := identityIndex)
    (serverKeyId := serverKeyId) bounded true target
variable {Reader Response : Type}
include allocation keygenBound packetsBound originalSigning encapBound registrationBound peerBound bytesBound functional generation bounded postBounded in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete original record-hop resource hypothesis is discharged at the actual initialized archival World client and its internally derived bill. -/
theorem record_hyp (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.RecordHyp budget codec route
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := n) configuration bounds first second budget previous
        (pure true) identityIndex serverKeyId)
      (bill budget bounds qGenerate qKeygen qPacket qRegistration qEncap qPeer qSign qBytes postCaps) := by
  intro target
  refine ⟨records (configuration := configuration) (bounds := bounds) (first := first) (second := second)
    (budget := budget) (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId)
    (bounded := bounded) target, ?_⟩
  intro kind
  exact billed (configuration := configuration) (allocation := allocation)
    (qKeygen := qKeygen) (qPacket := qPacket) (qRegistration := qRegistration) (qEncap := qEncap)
    (qPeer := qPeer) (qSign := qSign) (qBytes := qBytes) (keygenBound := keygenBound)
    (packetsBound := packetsBound) (originalSigning := originalSigning) (encapBound := encapBound)
    (registrationBound := registrationBound) (peerBound := peerBound) (bytesBound := bytesBound)
    (functional := functional) (bounds := bounds) (budget := budget) (first := first) (second := second)
    (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId)
    (qGenerate := qGenerate) (generation := generation) (postCaps := postCaps)
    (bounded := bounded) (postBounded := postBounded) target codec.frameRead route
    PqxdhRecordLiftProtocol.initialControl kind
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.firstBill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.firstBill
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bill
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.hash_bill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.hash_bill

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.work_with_world_billed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.work_with_world_billed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.billed_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.billed_with

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.billed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.billed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.record_hyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.record_hyp
