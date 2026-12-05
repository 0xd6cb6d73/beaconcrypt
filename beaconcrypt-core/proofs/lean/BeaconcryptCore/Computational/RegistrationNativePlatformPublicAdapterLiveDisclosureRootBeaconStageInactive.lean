-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePacking
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageActive
/-! Actual absent and non-InitSent Finish paths perform no first-record observation. Malformed raw responses retain the actual typed lifecycle; only their Stage observation is projected. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive
variable {n : Nat} {I KemSK E Auxiliary Log : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Logged" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.M
  (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (Log := Log)

private theorem owners_get (past : List Log) (owners : RegistrationNativeBeaconFrontend.State source) :
    ((StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
      (get : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary (RegistrationNativeBeaconFrontend.State source))) :
      Logged (RegistrationNativeBeaconFrontend.State source)).run past).run owners = pure ((owners, past), owners) := rfl

/-- Literal Finish on a missing owner has a pure unchanged tape and owner state before any environment effect. -/
theorem absent_run (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log) (index : Nat)
    (packet : Option registration.ResponsePacket) (past : List Log) (owners : RegistrationNativeBeaconFrontend.State source)
    (absent : owners[index]? = none) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish
      (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire note index packet).run past).run owners =
      pure (((.ok none : RustM (Option Pqxdh.Bytes)), past), owners) := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish
  rw [StateT.run_bind, StateT.run_bind, owners_get, pure_bind]
  simp only [absent]
  rfl

/-- Every literal non-InitSent owner phase has the same unchanged first-record tape, retaining the actual phase checks. -/
theorem inactive_run (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log) (index : Nat)
    (packet : Option registration.ResponsePacket) (past : List Log) (owners : RegistrationNativeBeaconFrontend.State source)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (selected : owners[index]? = some owner)
    (inactive : ∀ pending oneTime, owner.phase ≠ .initSent pending oneTime) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish
      (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire note index packet).run past).run owners =
      pure (((.ok none : RustM (Option Pqxdh.Bytes)), past), owners) := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish
  rw [StateT.run_bind, StateT.run_bind, owners_get, pure_bind]
  simp only [selected]
  cases phase : owner.phase with
  | initSent pending oneTime => exact (inactive pending oneTime phase).elim
  | fresh | freshWithCoins oneTime | established completed | aborted control => rfl

/-- Missing response bytes reach actual response-authentication rejection (the pre-verification retry outcome) and produce no first-record Stage in the literal complete factor. -/
theorem none_factor (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (note : RegistrationNativePlatformPublicAdapterSourceTrace.Stage → Log) (pending : registration.BeaconPending)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body (n := n) (mlSource := source) (E := E) (Auxiliary := Auxiliary)
      setup wire note pending .None owner oneTime = pure (.ok .rejected) := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body
  rw [RegistrationResponseExecutor.begin_malformed, simulateQ_pure]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive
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

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual typed absent-owner Finish Stage observation is the exact pure prior tape after complete native state packing. -/
theorem typed_absent (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (past : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.Tape) (before : JointState)
    (absent : (projected(before)).1.1.1.1.beacons[index]? = none) :
    (fun result => result.1.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed (n := n) (source := source) (E := E)
          setup checks wire (.inr (.finish index packet))).run past)).run (projected(before)) = pure past := by
  change (fun result => result.1.2) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish (n := n) (E := E) setup
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) id index packet).run past))).run (projected(before)) = _
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePacking.nested configuration created credential]
  rw [absent_run setup _ id index packet past _ absent]
  simp only [StateT.run_pure, simulateQ_pure, map_pure]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual typed non-InitSent Finish Stage observation is pure unchanged tape, with all current owner lookup and phase checks retained. -/
theorem typed_inactive (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (past : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.Tape) (before : JointState)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (selected : (projected(before)).1.1.1.1.beacons[index]? = some owner)
    (inactive : ∀ pending oneTime, owner.phase ≠ .initSent pending oneTime) :
    (fun result => result.1.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed (n := n) (source := source) (E := E)
          setup checks wire (.inr (.finish index packet))).run past)).run (projected(before)) = pure past := by
  change (fun result => result.1.2) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish (n := n) (E := E) setup
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) id index packet).run past))).run (projected(before)) = _
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePacking.nested configuration created credential]
  rw [inactive_run setup _ id index packet past _ owner selected inactive]
  simp only [StateT.run_pure, simulateQ_pure, map_pure]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Missing decoded response data still executes the real Finish lifecycle, but its actual Stage observation is exactly the prior tape in every owner phase. -/
theorem typed_none (wire : RegistrationNativeWire.Wire) (index : Nat)
    (past : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.Tape) (before : JointState) :
    (fun result => result.1.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed (n := n) (source := source) (E := E)
          setup checks wire (.inr (.finish index none))).run past)).run (projected(before)) = pure past := by
  cases selected : (projected(before)).1.1.1.1.beacons[index]? with
  | none => exact typed_absent configuration created credential wire index none past before selected
  | some owner =>
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | established completed | aborted control =>
      apply typed_inactive configuration created credential wire index none past before owner selected
      intro pending oneTime equal
      rw [phase] at equal
      cases equal
    | initSent pending oneTime =>
      change (fun result => result.1.2) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
          (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
            ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish (n := n) (E := E) setup
              (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) id index none).run past))).run (projected(before)) = _
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePacking.nested configuration created credential]
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.active_factor setup _ id index owner pending oneTime none past _ selected phase]
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageActive.active configuration created credential]
      rw [none_factor]
      simp only [StateT.run_pure, simulateQ_pure, map_pure]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual low response parsing preserves exactly the complete typed Finish Stage observation, including malformed bytes passed as None. -/
theorem free_finish (index : Nat) (raw : Slice U8)
    (past : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.Tape) (before : JointState) :
    (fun result => result.1.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free (n := n) (source := source) (E := E)
          setup checks (.inl (.inr (.finish index raw)))).run past)).run (projected(before)) =
    (fun result => result.1.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed (n := n) (source := source) (E := E)
          setup checks RegistrationNativeConcreteCodec.wire
            (.inr (.finish index (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire
              (TranscriptAuthParts.absSlice raw))))).run past)).run (projected(before)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, simulateQ_spec_query, RegistrationNativeRawAdapter.adapter,
    simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A literal raw Finish with no current owner has exactly the unchanged private Stage observation after its actual parser and lifecycle. -/
theorem raw_absent (index : Nat) (raw : Slice U8)
    (past : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.Tape) (before : JointState)
    (absent : (projected(before)).1.1.1.1.beacons[index]? = none) :
    (fun result => result.1.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free (n := n) (source := source) (E := E)
          setup checks (.inl (.inr (.finish index raw)))).run past)).run (projected(before)) = pure past := by
  rw [free_finish configuration created credential]
  exact typed_absent configuration created credential _ index _ past before absent

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A literal raw Finish on any non-InitSent phase retains the same pure Stage observation and its actual source refusal. -/
theorem raw_inactive (index : Nat) (raw : Slice U8)
    (past : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.Tape) (before : JointState)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (selected : (projected(before)).1.1.1.1.beacons[index]? = some owner)
    (inactive : ∀ pending oneTime, owner.phase ≠ .initSent pending oneTime) :
    (fun result => result.1.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free (n := n) (source := source) (E := E)
          setup checks (.inl (.inr (.finish index raw)))).run past)).run (projected(before)) = pure past := by
  rw [free_finish configuration created credential]
  exact typed_inactive configuration created credential _ index _ past before owner selected inactive

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Malformed response bytes keep the actual consumed/aborted native lifecycle while adding no first-record Stage, even for a live pending owner. -/
theorem raw_malformed (index : Nat) (raw : Slice U8)
    (past : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.Tape) (before : JointState)
    (malformed : RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = none) :
    (fun result => result.1.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free (n := n) (source := source) (E := E)
          setup checks (.inl (.inr (.finish index raw)))).run past)).run (projected(before)) = pure past := by
  rw [free_finish configuration created credential, malformed]
  exact typed_none configuration created credential _ index past before

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Oversized raw response bytes follow the same real consumed/aborted lifecycle and have exactly the pure unchanged Stage observation. -/
theorem raw_oversized (index : Nat) (raw : Slice U8)
    (past : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.Tape) (before : JointState)
    (oversized : CborSizing.maxMessageSize < (TranscriptAuthParts.absSlice raw).length) :
    (fun result => result.1.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free (n := n) (source := source) (E := E)
          setup checks (.inl (.inr (.finish index raw)))).run past)).run (projected(before)) = pure past := by
  apply raw_malformed configuration created credential index raw past before
  simp only [RegistrationNativeWire.readResponse, Nat.not_le.mpr oversized, ite_false]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.absent_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.absent_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.inactive_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.inactive_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.none_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.none_factor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.typed_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.typed_absent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.typed_inactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.typed_inactive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.typed_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.typed_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.free_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.free_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.raw_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.raw_absent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.raw_inactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.raw_inactive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.raw_malformed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.raw_malformed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.raw_oversized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageInactive.raw_oversized
