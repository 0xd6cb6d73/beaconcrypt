-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessRoster
/-! The source witness's exact session and public KEM linkage are recoverable from its masked client snapshot, by the same selected occurrence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessLink
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)

open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty Origin)
local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Snapshot)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (recordOwner)

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView (viewSnapshot)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A selected source occurrence has exactly its own computed birth metadata in the client snapshot. -/
theorem origin_view (snapshot : Snapshot (n := n) configuration created credential)
    (origin : Origin) (current : ratchet.concrete.ConcreteRatchetKernel)
    (chosen : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration created credential snapshot = some (origin, current)) :
    (viewSnapshot configuration created credential snapshot).origin = some (info snapshot.before.1.2 origin) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at chosen
  obtain ⟨kernel, present, stored, storedAt, same, kernelEq⟩ := chosen
  rw [same] at storedAt
  simp only [viewSnapshot, RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf, roots,
    storedAt, Option.map_some]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The tested session is read from the same client birth occurrence or the unchanged public owner transcript. -/
theorem session_view (transcript : List PqxdhDeploymentInterface.Entry)
    (snapshot : Snapshot (n := n) configuration created credential)
    (valid : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.Valid configuration created credential snapshot.before)
    (origin : Origin) (current : ratchet.concrete.ConcreteRatchetKernel)
    (chosen : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration created credential snapshot = some (origin, current)) :
    RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession configuration created credential transcript snapshot =
      (match snapshot.scope.handle with
      | .peer _ => (viewSnapshot configuration created credential snapshot).origin.bind (·.session)
      | .owner index => RegistrationNativePlatformPublicAdapterLiveFsWitness.ownerSession
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) transcript index) := by
  cases route : snapshot.scope.handle with
  | peer identifier =>
    rw [RegistrationNativePlatformPublicAdapterLiveFsServerView.session_tested
      configuration created credential transcript snapshot valid origin current chosen identifier route]
    rw [origin_view configuration created credential snapshot origin current chosen]
    rfl
  | owner index =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession, route]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The KEM linkage uses exactly the same ordered public-key family and same selected session in the client view. -/
theorem link_view (transcript : List PqxdhDeploymentInterface.Entry)
    (snapshot : Snapshot (n := n) configuration created credential)
    (valid : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.Valid configuration created credential snapshot.before)
    (aligned : RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.Aligned setup
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.native configuration created credential snapshot))
    (origin : Origin) (current : ratchet.concrete.ConcreteRatchetKernel)
    (chosen : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration created credential snapshot = some (origin, current)) :
    RegistrationNativePlatformPublicAdapterLiveFsWitness.snapshotLink configuration created credential transcript snapshot =
      clientLink setup.source.crypto transcript (viewSnapshot configuration created credential snapshot) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsWitness.snapshotLink clientLink
  rw [session_view configuration created credential transcript snapshot valid origin current chosen]
  rw [RegistrationNativePlatformPublicAdapterLiveFsClientWitnessRoster.keys_aligned setup
    (RegistrationNativePlatformPublicAdapterLiveFsWitness.native configuration created credential snapshot) aligned]
  unfold viewSnapshot
  cases snapshot.scope.handle <;> rfl

#guard_full_output_values session_view includes [RegistrationNativePlatformPublicAdapterLiveFsServerView.session_tested]
#guard_full_output_values link_view includes [session_view,
  RegistrationNativePlatformPublicAdapterLiveFsClientWitnessRoster.keys_aligned]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessLink

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessLink.origin_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessLink.origin_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessLink.session_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessLink.session_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessLink.link_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessLink.link_view
