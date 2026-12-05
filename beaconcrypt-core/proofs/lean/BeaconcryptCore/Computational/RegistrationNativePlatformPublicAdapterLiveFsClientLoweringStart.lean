-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringInvariant
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringHistoryView
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize
/-! The executable client starts empty at the literal same successful source constructor; constructor refusal stays outside this initialized branch. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState

def initial {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK : Type} :
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK :=
  ⟨RegistrationNativeLedger.empty, fun _ => none, [], ⟨0, []⟩, false⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering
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

open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
local notation "Record" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) configuration created credential

open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (afterLow)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide (newObs)
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Trace (n := n) configuration created credential





variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The initialized source has the executable client's literal empty ledger, root map, snapshots, history and flag. -/
theorem initial_view (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (returned : packet.val.1.ready = some ready) :
    view configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
        identityIndex identifier rng previous packet ready returned, false) = ClientState.initial := by
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The client service starts with the original native/platform state and the exact empty root Book and collector. -/
theorem initial_side (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (returned : packet.val.1.ready = some ready) :
    sideOf configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
        identityIndex identifier rng previous packet ready returned, false) =
      ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project (ready.initial.state, previous),
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.emptyBook), {}) := by
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual source constructor internally provides both invariants needed by the lowering. -/
theorem initial_inv (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (returned : packet.val.1.ready = some ready) :
    Inv configuration ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
        identityIndex identifier rng previous packet ready returned, false) :=
  ⟨RegistrationNativePlatformPublicAdapterLiveFsStopLaws.initial_inv configuration objects ensureInit serverEd
      identityIndex identifier rng previous packet ready returned,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringHistory.initial_counted configuration objects ensureInit serverEd
      identityIndex identifier rng previous packet ready returned⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal successful constructor's private KEM pool has no write-only receipts to erase. -/
theorem initial_normalized (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide
      (sideOf configuration ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false)) =
      sideOf configuration ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false) := by
  rw [initial_side configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned]
  have empty_pool := (RegistrationNativePlatformPublicAdapterInitializationPhysical.ready_shape setup configuration.generator
    configuration.view previous identityIndex identifier rng packet.val ready packet.property returned).2.1
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeSide,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.normalizeRoot,
    RegistrationNativePlatformPublicAdapterLiveFsKemSource.normalize,
    RegistrationNativePlatformPublicAdapterArchivalKemNative.project, empty_pool]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.initial_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.initial_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.initial_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.initial_side

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.initial_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.initial_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.initial_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.initial_normalized

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.initial_inv includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.initial_inv,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringHistory.initial_counted]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.initial_normalized includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical.ready_shape]
