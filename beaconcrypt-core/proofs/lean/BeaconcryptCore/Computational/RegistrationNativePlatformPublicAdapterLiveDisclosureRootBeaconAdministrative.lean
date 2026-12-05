-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! Actual outer Beacon administration uses the original masked native get/put leaves. The shared platform, private KEM pool, root/HMAC Book and dependency Trace are retained exactly. Existing uniform-only masking is explicit; on the actual projected joint state, get leaves the entire collected state unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative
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

noncomputable def get : OracleComp RootSpec Client :=
  simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get)

noncomputable def put (after : Client) : OracleComp RootSpec Unit :=
  simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (RegistrationNativeKemServerInterface.put after))

def replace (after : Client) (before : RootState) : RootState :=
  (((RegistrationNativeKemServerState.mask after, before.1.1.2), before.1.2), before.2)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual native read exposes and stores precisely the uniform-masked Client, retaining the complete platform, KEM pool and root/HMAC Book. -/
theorem get_native (before : RootState) :
    (simulateQ rootImplementation (get (n := n) (source := source) (E := E) (KemSK := KemSK))).run before =
      pure (RegistrationNativeKemServerState.mask before.1.1.1, replace before.1.1.1 before) := by
  simp only [get, RegistrationNativeKemServerInterface.get, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation,
    RegistrationNativeKemInterface.source, RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual native write changes only the masked Client, retaining every platform, private-pool and Book coordinate. -/
theorem put_native (after : Client) (before : RootState) :
    (simulateQ rootImplementation (put (n := n) (source := source) (E := E) (KemSK := KemSK) after)).run before =
      pure ((), replace after before) := by
  simp only [put, RegistrationNativeKemServerInterface.put, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation,
    RegistrationNativeKemInterface.source, RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Collection of this actual non-root administrative read retains the entire root history and callback clock as well. -/
theorem get_collected (before : Collected) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      (get (n := n) (source := source) (E := E) (KemSK := KemSK))).run before =
      pure (RegistrationNativeKemServerState.mask before.1.1.1.1, (replace before.1.1.1.1 before.1, before.2)) := by
  simp only [get, RegistrationNativeKemServerInterface.get, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed]
  change (fun result => (result.1, result.2, before.2)) <$>
    (simulateQ rootImplementation (get (n := n) (source := source) (E := E) (KemSK := KemSK))).run before.1 = _
  rw [get_native configuration created credential]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Collection of an actual native write adds no root receipt or Stage and preserves the complete prior dependency Trace. -/
theorem put_collected (after : Client) (before : Collected) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      (put (n := n) (source := source) (E := E) (KemSK := KemSK) after)).run before =
      pure ((), (replace after before.1, before.2)) := by
  simp only [put, RegistrationNativeKemServerInterface.put, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed]
  change (fun result => (result.1, result.2, before.2)) <$>
    (simulateQ rootImplementation (put (n := n) (source := source) (E := E) (KemSK := KemSK) after)).run before.1 = _
  rw [put_native configuration created credential]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual already-projected joint opening state is unchanged by this read; mask idempotence is derived internally. -/
theorem get_joint (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      (get (n := n) (source := source) (E := E) (KemSK := KemSK))).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before) =
      pure ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before).1.1.1.1,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before) := by
  rw [get_collected configuration created credential]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative
variable {n : Nat} {KemSK E A Log S : Type} {source : RegistrationNativeMldsa.Source}
local notation "Spec" => RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

/-- Lifting any literal original owner/environment continuation retains the added private Stage tape under the actual outer Beacon state packing. -/
theorem old_tape (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A)
    (past : List Log) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon (n := n) (source := source) (E := E) (KemSK := KemSK)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.old (E := E) (Log := Log) work).run past) =
      (fun value => (value, past)) <$>
        RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon (n := n) (source := source) (E := E) (KemSK := KemSK)
          (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (E := E) work) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.old,
    StateT.run_lift, bind_pure_comp]
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.beacon_map _ _

/-- The complete actual terminal continuation keeps every Stage across source abort, failure, divergence and known-kernel installation. -/
theorem terminal_tape (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (reply : RustM (Option registration.CompletedBeacon)) (past : List Log) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon (n := n) (source := source) (E := E) (KemSK := KemSK)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.terminal
        (n := n) (KemSK := KemSK) (E := E) (Auxiliary := RegistrationServerRoleBackend.State) (Log := Log) index owner reply).run past) =
      (fun value => (value, past)) <$>
        RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon (n := n) (source := source) (E := E) (KemSK := KemSK)
          (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
            (RegistrationNativeFinishFactor.terminal index owner reply)) :=
  old_tape _ past

/-- Full source interpretation of the actual terminal retains its entire mutable state and the identical earlier Stage tape. -/
theorem terminal_interpreted (implementation : QueryImpl Spec (StateT S ProbComp))
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (reply : RustM (Option registration.CompletedBeacon)) (past : List Log) (before : S) :
    (simulateQ implementation (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon (n := n) (source := source) (E := E) (KemSK := KemSK)
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.terminal
        (n := n) (KemSK := KemSK) (E := E) (Auxiliary := RegistrationServerRoleBackend.State) (Log := Log) index owner reply).run past))).run before =
      (fun result => ((result.1, past), result.2)) <$>
        (simulateQ implementation (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon (n := n) (source := source) (E := E) (KemSK := KemSK)
          (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
            (RegistrationNativeFinishFactor.terminal index owner reply)))).run before := by
  rw [terminal_tape, simulateQ_map, StateT.run_map]

/-- Every actual interpreted terminal outcome preserves the Stage tape independently of its physical update or protocol result. -/
theorem terminal_supported (implementation : QueryImpl Spec (StateT S ProbComp))
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (reply : RustM (Option registration.CompletedBeacon)) (past : List Log) (before : S)
    (result : (RustM (Option Pqxdh.Bytes) × List Log) × S)
    (supported : result ∈ support
      ((simulateQ implementation (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon (n := n) (source := source) (E := E) (KemSK := KemSK)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.terminal
          (n := n) (KemSK := KemSK) (E := E) (Auxiliary := RegistrationServerRoleBackend.State) (Log := Log) index owner reply).run past))).run before)) :
    result.1.2 = past := by
  rw [terminal_interpreted, support_map] at supported
  obtain ⟨actual, _called, same⟩ := supported
  cases same
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.put_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.put_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get_collected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get_collected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.put_collected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.put_collected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.get_joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.old_tape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.old_tape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.terminal_tape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.terminal_tape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.terminal_interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.terminal_interpreted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.terminal_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAdministrative.terminal_supported
