-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! A supported actual outer Beacon callback reaches its literal nested controller on the same source backend. Both final administrative operations preserve the original complete root trace. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPackingCut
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

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual owner/environment wrapper reaches its own nested source controller and retains the entire original root trace through the final real native write. -/
theorem nested (work : Logged A) (past later : List Log)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential)
    (after : Collected) (reply : A)
    (supported : ((reply, later), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon (work.run past))).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before))) :
    ∃ owners environment middle,
      ((((reply, later), owners), environment), middle) ∈ support
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
          (((work.run past).run
            (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before).1.1.1.1.beacons).run
              (RegistrationWorldAgreementCompiler.erase
                (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before).1.1.1.1.server.world))).run
                  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before)) ∧
      after.2 = middle.2 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon at supported
  simp only [simulateQ_bind, StateT.run_bind] at supported
  have firstRead := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get_joint configuration created credential before
  dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get] at firstRead
  rw [firstRead] at supported
  simp only [pure_bind] at supported
  rw [mem_support_bind_iff] at supported
  obtain ⟨⟨⟨⟨⟨actual, tape⟩, owners⟩, environment⟩, middle⟩, called, suffix⟩ := supported
  have nextRead := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get_collected (n := n) configuration created credential
  dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get] at nextRead
  rw [nextRead] at suffix
  simp only [pure_bind] at suffix
  have writeBack := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.put_collected (n := n) configuration created credential
  dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.put] at writeBack
  rw [writeBack] at suffix
  simp only [pure_bind, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at suffix
  have answer := congrArg Prod.fst suffix
  have traceEq := congrArg (fun result => result.2.2) suffix
  have replyEq : reply = actual := congrArg Prod.fst answer
  have tapeEq : later = tape := congrArg Prod.snd answer
  rw [← replyEq, ← tapeEq] at called
  exact ⟨owners, environment, middle, called, traceEq⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPackingCut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPackingCut.nested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPackingCut.nested
