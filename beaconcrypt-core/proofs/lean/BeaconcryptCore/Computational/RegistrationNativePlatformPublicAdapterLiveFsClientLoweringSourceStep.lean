-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringView
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeJoint
/-! Actual lower callbacks have the exact private client root, snapshot and read-clock update. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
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

/-- Every actual lower callback has exactly the private client update, including its pre-call snapshot. -/
theorem low_view (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (ledger : RegistrationNativeLedger.State) (before after : Trace) (flag : Bool)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (supported : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
      configuration created credential correct currentScope query).run before)) :
    view configuration created credential ((ledger, after), flag) =
      afterLow currentScope query reply (newObs before.1.1.2.2 after.1.1.2.2)
        (RegistrationNativePlatformPublicAdapterLiveFsServerView.opening configuration created credential before.1.1)
        (view configuration created credential ((ledger, before), flag)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.baseHandler, StateT.run, Functor.map_map,
    support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  have rootsStep := RegistrationNativePlatformPublicAdapterLiveFsServerView.roots_step
    configuration created credential correct query before.1.1 actual.2 actual.1 called
  unfold view afterLow
  rw [rootsStep]
  congr 1
  cases currentScope with
  | none => rfl
  | some selected =>
    cases sending : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.isSend query <;>
      simp [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note,
        RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.note, sending,
        viewSnapshot, RegistrationNativePlatformPublicAdapterLiveFsServerView.opening]
    rfl


/-- Executing the private low client preserves the actual lower reply, source backend and complete projected private client. -/
theorem low_client (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (ledger : RegistrationNativeLedger.State) (before : Trace) (flag : Bool) :
    (simulateQ (side setup checks rootImplementation)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow currentScope query).run
        (view configuration created credential ((ledger, before), flag)))).run
          (sideOf configuration created credential ((ledger, before), flag)) =
      (fun result => ((result.1, view configuration created credential ((ledger, result.2), flag)),
        sideOf configuration created credential ((ledger, result.2), flag))) <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
        configuration created credential correct currentScope query).run before := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.run_source]
  simp only [sideOf, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState]
  rw [RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.get_side]
  simp only [pure_bind]
  have joined := RegistrationNativePlatformPublicAdapterLiveFsRootFreeJoint.joint_low configuration created credential correct
    (RegistrationNativePlatformPublicAdapterLiveFsServerView.opening configuration created credential before.1.1).parsedAccepts query before.1.1
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState,
    RegistrationNativePlatformPublicAdapterLiveFsServerView.opening] at joined
  rw [joined]
  simp only [bind_pure_comp]
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.baseHandler, StateT.run, Functor.map_map]
  apply PqxdhDeploymentEnvironmentReal.map_congr_support
  intro result supported
  have projected := low_view configuration created credential correct currentScope query ledger before
    ((result.2, { before.1.2.1 with history := RegistrationNativePlatformPublicAdapterLiveDisclosure.tick before.1.2.1.history }, before.1.2.2),
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note configuration created credential currentScope query before.1 before.2)
    flag result.1 (by
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.baseHandler, StateT.run, Functor.map_map, support_map]
      exact ⟨result, supported, rfl⟩)
  rw [projected]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_client

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.roots_step]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.run_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.get_side,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeJoint.joint_low,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_view]
