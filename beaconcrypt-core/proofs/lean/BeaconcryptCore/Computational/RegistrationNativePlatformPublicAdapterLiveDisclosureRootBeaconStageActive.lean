-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePacking
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! The real early phase update and every actual terminal installation preserve the Stage observation of the complete source factor. This does not remove their source effects from the execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageActive
private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem pure_apply {T X : Type} {m : Type → Type} [Monad m] (value : X) (before : T) :
    (pure value : StateT T m X) before = pure (value, before) := rfl

private theorem modify_apply {T : Type} {m : Type → Type} [Monad m] (function : T → T) (before : T) :
    (modify function : StateT T m Unit) before = pure ((), function before) := rfl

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

local notation "Log" => RegistrationNativePlatformPublicAdapterSourceTrace.Stage
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal active controller has exactly the observed factor Stage tree, including all actual root and record effects before its deterministic installation. -/
theorem active (wire : RegistrationNativeWire.Wire) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (pending : registration.BeaconPending)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (packet : core.option.Option registration.ResponsePacket)
    (past : List Log) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) (before : Collected) :
    (fun result => result.1.1.1.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        ((((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.active
          (n := n) (E := E) setup wire id index owner pending oneTime packet).run past).run owners).run environment)).run before =
      (fun result => result.1.2.2) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
          ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body
            (n := n) (E := E) setup wire id pending packet owner oneTime).run (environment, past))).run before := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.delayed_phase]
  simp only [StateT.run_bind, simulateQ_bind, map_bind]
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.lift,
    StateT.run, simulateQ_map, map_apply, bind_map_left]
  conv_rhs => rw [map_eq_pure_bind]
  apply bind_congr
  rintro ⟨⟨reply, nextEnvironment, later⟩, after⟩
  let nextOwners := match owners[index]? with
    | none => owners
    | some current => owners.set index {current with phase := .aborted (RegistrationResponse.abortedState pending)}
  have terminal := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.terminal_stage configuration created credential
    index owner reply later nextOwners nextEnvironment after
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.old,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld,
    RegistrationNativeBeaconFrontend.updatePhase, StateT.lift, StateT.run,
    StateT.monad_bind_def, StateT.bind, StateT.monad_pure_def, StateT.pure,
    modify_apply, pure_apply, simulateQ_pure, pure_bind, map_pure, bind_pure_comp, nextOwners, Prod.map_def, id_eq] at terminal ⊢
  convert terminal using 1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete actual active Finish callback, including owner lookup and real installation, has the same Stage tree as the literal current Native factor sample. -/
theorem finish (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (pending : registration.BeaconPending)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (selected : before.1.1.1.1.1.beacons[index]? = some owner)
    (phase : owner.phase = .initSent pending oneTime) (past : List Log) :
    (fun result => result.1.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
          ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish
            (n := n) (E := E) setup wire id index packet).run past))).run
              (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before) =
      Prod.snd <$> RegistrationNativePlatformPublicAdapterFinishLoggedFactor.sample setup wire id
        RegistrationNativePlatformMldsaProgram.coins checks configuration.agreement.representation created pending packet
          owner oneTime before.1.1.1.1.1 before.1.1.1.1.2 past := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePacking.nested configuration created credential]
  have ownerSelected : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before).1.1.1.1.beacons[index]? = some owner := selected
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.active_factor setup wire id index owner pending oneTime
    packet past _ ownerSelected phase]
  rw [active configuration created credential]
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysical.body configuration created credential correct
    wire id pending packet owner oneTime before.1.1.1.1.1 before.1.1.1.1.2 past before.2.1 before.2.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageActive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageActive.active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageActive.active

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageActive.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageActive.finish
