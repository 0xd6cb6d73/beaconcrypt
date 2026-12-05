-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageLow
/-! An actual successful Finish reply derives its opening current Native owner and InitSent phase. Missing and nonpending owners have literal pure None replies through the same parser, owner/environment packing and collected source service. No successful-body premise is an input. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)



variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable {A : Type}
local notation "NativeState" => RegistrationNativeExperiment.State n KemSK source
local notation "Backend" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "RootState" => Backend × Book
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace RootState
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)



local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "model" => RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential
local notation "calls" => RegistrationNativePlatformPublicAdapterDispatcher.calls (n := n) configuration created credential


local notation "Client" => RegistrationNativeKemServerState.State n source
local notation "RootSpec" => RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Collected" => RootState × Trace


local notation "JointState" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
local notation "projected(" before ")" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before
local notation "Tape" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.Tape

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem packed_pure (work : RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source)
    (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) A)
    (value : A) (before : JointState)
    (quiet : ((work.run (projected(before)).1.1.1.1.beacons).run
      (RegistrationWorldAgreementCompiler.erase (projected(before)).1.1.1.1.server.world)) =
        pure ((value, (projected(before)).1.1.1.1.beacons), RegistrationWorldAgreementCompiler.erase (projected(before)).1.1.1.1.server.world)) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon work)).run (projected(before)) = pure value := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  have firstRead := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get_joint configuration created credential before
  dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get] at firstRead
  rw [firstRead]
  simp only [pure_bind]
  rw [quiet]
  simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  rw [firstRead]
  simp only [pure_bind]
  have writeBack := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.put_collected (n := n) configuration created credential
  dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.put] at writeBack
  rw [writeBack]
  simp only [pure_bind, map_pure]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual absent-owner Finish returns None and the prior tape through the complete native outer packing. -/
theorem typed_absent (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (past : Tape) (before : JointState) (absent : (projected(before)).1.1.1.1.beacons[index]? = none) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed (n := n) (source := source) (E := E)
        setup checks wire (.inr (.finish index packet))).run past)).run (projected(before)) = pure ((.ok none : RustM (Option Pqxdh.Bytes)), past) := by
  apply packed_pure configuration created credential
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.absent_run setup _ id index packet past _ absent]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual non-InitSent Finish also returns its literal None and unchanged private tape on every current phase. -/
theorem typed_inactive (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (past : Tape) (before : JointState) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (selected : (projected(before)).1.1.1.1.beacons[index]? = some owner)
    (inactive : ∀ pending oneTime, owner.phase ≠ .initSent pending oneTime) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed (n := n) (source := source) (E := E)
        setup checks wire (.inr (.finish index packet))).run past)).run (projected(before)) = pure ((.ok none : RustM (Option Pqxdh.Bytes)), past) := by
  apply packed_pure configuration created credential
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.inactive_run setup _ id index packet past _ owner selected inactive]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A supported actual typed Finish returning application bytes derives its original owner lookup and live InitSent phase internally. -/
theorem typed (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (past : Tape) (before : JointState) (result : (RustM (Option Pqxdh.Bytes) × Tape) × Collected) (bytes : Pqxdh.Bytes)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed (n := n) (source := source) (E := E)
        setup checks wire (.inr (.finish index packet))).run past)).run (projected(before))))
    (success : result.1.1 = .ok (some bytes)) :
    ∃ owner pending oneTime, (projected(before)).1.1.1.1.beacons[index]? = some owner ∧ owner.phase = .initSent pending oneTime := by
  have observed : result.1 ∈ support (Prod.fst <$> ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed (n := n) (source := source) (E := E)
        setup checks wire (.inr (.finish index packet))).run past)).run (projected(before)))) := by
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  cases selected : (projected(before)).1.1.1.1.beacons[index]? with
  | none =>
    rw [typed_absent configuration created credential wire index packet past before selected, mem_support_pure_iff] at observed
    have noSome := (congrArg Prod.fst observed).symm.trans success
    cases noSome
  | some owner =>
    cases phase : owner.phase with
    | initSent pending oneTime => exact ⟨owner, pending, oneTime, rfl, phase⟩
    | fresh | freshWithCoins oneTime | established completed | aborted control =>
      have inactive : ∀ pending oneTime, owner.phase ≠ .initSent pending oneTime := by
        intro pending oneTime same
        rw [phase] at same
        cases same
      rw [typed_inactive configuration created credential wire index packet past before owner selected inactive, mem_support_pure_iff] at observed
      have noSome := (congrArg Prod.fst observed).symm.trans success
      cases noSome

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Parsing an actual raw Finish changes only its returned public option, retaining the same full typed execution, Tape and collected backend. -/
theorem free_program (index : Nat) (raw : Slice U8) (past : Tape) (before : JointState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free (n := n) (source := source) (E := E)
        setup checks (.inl (.inr (.finish index raw)))).run past)).run (projected(before)) =
      (fun result => ((RegistrationNativeRawAdapter.resultOption result.1.1, result.1.2), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
          ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed (n := n) (source := source) (E := E)
            setup checks RegistrationNativeConcreteCodec.wire
              (.inr (.finish index (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire
                (TranscriptAuthParts.absSlice raw))))).run past)).run (projected(before)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, simulateQ_spec_query, RegistrationNativeRawAdapter.adapter,
    simulateQ_map, StateT.run_map]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A supported successful parsed Finish derives the literal typed success with the same entire later Tape and collected state. -/
theorem free_support (index : Nat) (raw : Slice U8) (past : Tape) (before : JointState)
    (result : (Option Pqxdh.Bytes × Tape) × Collected) (bytes : Pqxdh.Bytes)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free (n := n) (source := source) (E := E)
        setup checks (.inl (.inr (.finish index raw)))).run past)).run (projected(before))))
    (success : result.1.1 = some bytes) :
    ∃ actual, actual ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed (n := n) (source := source) (E := E)
        setup checks RegistrationNativeConcreteCodec.wire (.inr (.finish index
          (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))))).run past)).run (projected(before))) ∧
      actual.1.1 = .ok (some bytes) ∧ actual.1.2 = result.1.2 ∧ actual.2 = result.2 := by
  rw [free_program configuration created credential, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  have replyEq := congrArg (fun reached => reached.1.1) same
  change RegistrationNativeRawAdapter.resultOption actual.1.1 = result.1.1 at replyEq
  have expected := replyEq.trans success
  have nativeSuccess : actual.1.1 = .ok (some bytes) := by
    cases returned : actual.1.1 with
    | fail error | div => simp only [returned, RegistrationNativeRawAdapter.resultOption] at expected; cases expected
    | ok value =>
      simp only [returned, RegistrationNativeRawAdapter.resultOption] at expected
      exact congrArg RustM.ok expected
  exact ⟨actual, called, nativeSuccess, congrArg (fun reached => reached.1.2) same, congrArg Prod.snd same⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual raw successful Finish derives an opening pending owner, preserving original parsing and refusal behavior. -/
theorem free (index : Nat) (raw : Slice U8) (past : Tape) (before : JointState)
    (result : (Option Pqxdh.Bytes × Tape) × Collected) (bytes : Pqxdh.Bytes)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free (n := n) (source := source) (E := E)
        setup checks (.inl (.inr (.finish index raw)))).run past)).run (projected(before))))
    (success : result.1.1 = some bytes) :
    ∃ owner pending oneTime, (projected(before)).1.1.1.1.beacons[index]? = some owner ∧ owner.phase = .initSent pending oneTime := by
  obtain ⟨actual, called, nativeSuccess, _tape, _backend⟩ := free_support configuration created credential index raw past before result bytes supported success
  exact typed configuration created credential _ index _ past before actual bytes called nativeSuccess

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual low callback clock and parser retain the same successful typed Finish, full later Tape and entire collected state. -/
theorem low_support (index : Nat) (raw : Slice U8) (past : Tape) (before : JointState)
    (result : Option Pqxdh.Bytes × (Collected × Tape)) (bytes : Pqxdh.Bytes)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low setup checks rootImplementation
        (.inl (.inr (.finish index raw)))).run (projected(before), past)))
    (success : result.1 = some bytes) :
    ∃ actual, actual ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed (n := n) (source := source) (E := E)
        setup checks RegistrationNativeConcreteCodec.wire (.inr (.finish index
          (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))))).run past)).run
            (projected(RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageLow.entered configuration created credential before (.inl (.inr (.finish index raw)))))) ∧
      actual.1.1 = .ok (some bytes) ∧ actual.1.2 = result.2.2 ∧ actual.2 = result.2.1 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low, StateT.run, support_map] at supported
  obtain ⟨inner, called, same⟩ := supported
  have calledEntered : inner ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free (n := n) (source := source) (E := E)
        setup checks (.inl (.inr (.finish index raw)))).run past)).run
          (projected(RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageLow.entered configuration created credential before (.inl (.inr (.finish index raw)))))) := called
  have innerSuccess : inner.1.1 = some bytes := (congrArg Prod.fst same).trans success
  obtain ⟨actual, actualCalled, nativeSuccess, tapeEq, backendEq⟩ := free_support configuration created credential index raw past
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageLow.entered configuration created credential before (.inl (.inr (.finish index raw)))) inner bytes calledEntered innerSuccess
  exact ⟨actual, actualCalled, nativeSuccess, tapeEq.trans (congrArg (fun reached => reached.2.2) same), backendEq.trans (congrArg (fun reached => reached.2.1) same)⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every supported successful actual low Finish internally derives its current opening owner and InitSent phase, without a successful-body premise. -/
theorem low (index : Nat) (raw : Slice U8) (past : Tape) (before : JointState)
    (result : Option Pqxdh.Bytes × (Collected × Tape)) (bytes : Pqxdh.Bytes)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low setup checks rootImplementation
        (.inl (.inr (.finish index raw)))).run (projected(before), past)))
    (success : result.1 = some bytes) :
    ∃ owner pending oneTime, (projected(before)).1.1.1.1.beacons[index]? = some owner ∧ owner.phase = .initSent pending oneTime := by
  obtain ⟨actual, called, nativeSuccess, _tape, _backend⟩ := low_support configuration created credential index raw past before result bytes supported success
  exact typed configuration created credential _ index _ past
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageLow.entered configuration created credential before (.inl (.inr (.finish index raw)))) actual bytes called nativeSuccess

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.typed_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.typed_absent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.typed_inactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.typed_inactive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.free_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.free_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.free_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.free_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.low_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.low_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.low
