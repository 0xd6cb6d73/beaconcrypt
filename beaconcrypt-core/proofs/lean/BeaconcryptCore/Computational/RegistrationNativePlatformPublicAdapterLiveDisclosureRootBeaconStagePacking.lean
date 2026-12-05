-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! The actual outer Beacon owner/environment packing changes no private Stage observation. Both masked native administrative reads and the real final write are interpreted in the same collected backend. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePacking
private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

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

variable {Log : Type}
local notation "Logged" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.M
  (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) (Log := Log)
local notation "Factor" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.M
  (mlSource := source) (E := E) n KemSK RegistrationServerRoleBackend.State Log

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual outer owner/environment packing retains the exact nested Stage observation through both native reads and its final write. -/
theorem nested (work : Logged A) (past : List Log)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential) :
    (fun result => result.1.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
          (work.run past))).run
            (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before) =
      (fun result => result.1.1.1.2) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
          (((work.run past).run
            (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before).1.1.1.1.beacons).run
              (RegistrationWorldAgreementCompiler.erase
                (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before).1.1.1.1.server.world))).run
                  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  have firstRead := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get_joint configuration created credential before
  dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get] at firstRead
  rw [firstRead]
  simp only [pure_bind, StateT.run]
  conv_rhs => rw [map_eq_pure_bind]
  apply bind_congr
  rintro ⟨⟨⟨⟨reply, later⟩, owners⟩, environment⟩, after⟩
  have nextRead := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get_collected (n := n) configuration created credential
  dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get, StateT.run] at nextRead
  rw [nextRead]
  simp only [pure_bind, simulateQ_pure]
  have writeBack := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.put_collected (n := n) configuration created credential
  dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.put, StateT.run] at writeBack
  rw [writeBack]
  simp only [pure_bind]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual source owner/environment packing retains the exact observed factor Stage tree, including its full original root leaves. -/
theorem factor (work : Factor A) (past : List Log)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential) :
    (fun result => result.1.2) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
          ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.lift work).run past))).run
            (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before) =
      (fun result => result.1.2.2) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
          (work.run (RegistrationWorldAgreementCompiler.erase
            (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before).1.1.1.1.server.world,
              past))).run
                (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  have firstRead := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get_joint configuration created credential before
  dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get] at firstRead
  rw [firstRead]
  simp only [pure_bind, RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.lift,
    StateT.run, simulateQ_map, map_apply, bind_map_left]
  conv_rhs => rw [map_eq_pure_bind]
  apply bind_congr
  rintro ⟨⟨reply, environment, later⟩, after⟩
  have nextRead := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get_collected (n := n) configuration created credential
  dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get, StateT.run] at nextRead
  rw [nextRead]
  simp only [pure_bind, simulateQ_pure]
  have writeBack := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.put_collected (n := n) configuration created credential
  dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.put, StateT.run] at writeBack
  rw [writeBack]
  simp only [pure_bind]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePacking

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePacking.factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePacking.factor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePacking.nested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePacking.nested
