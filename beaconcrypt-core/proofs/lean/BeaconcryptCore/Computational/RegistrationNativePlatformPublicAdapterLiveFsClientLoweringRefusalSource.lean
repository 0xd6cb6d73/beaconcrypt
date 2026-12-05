-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRefusal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual
/-! The permitted address exclusion preserves the exact executable read computation at the actual source getter. -/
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


open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead (clientRead)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Local refusal changes no query, reply or backend state for any actual allowed read. -/
theorem read_refusal (policy : Policy n source) (refused : Option Nat)
    (unreached : Unreached configuration created credential policy refused)
    (before : Record × Bool) (held : Inv configuration created credential before)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) :
    (simulateQ (side setup checks rootImplementation)
      ((clientRead created credential policy refused request).run (view configuration created credential before))).run
        (sideOf configuration created credential before) =
      (simulateQ (side setup checks rootImplementation)
      ((clientRead created credential policy none request).run (view configuration created credential before))).run
        (sideOf configuration created credential before) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.run_source,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.run_source]
  simp only [sideOf, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState]
  rw [RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.get_side]
  simp only [pure_bind]
  simp only [view]
  cases quiet : policy before.1.1.ledger.transcript
    (RegistrationNativeKemServerState.project
      (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf configuration created credential before.1.2)) request with
  | true =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf] at quiet
    simp only [quiet, ite_true]
  | false =>
    have allowed := answer_allowed configuration created credential policy refused unreached before held request quiet
    simp only [RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf] at quiet allowed
    simp only [quiet, Bool.false_eq_true, ite_false]
    rw [allowed]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.read_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.read_refusal

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.read_refusal includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.answer_allowed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.run_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.get_side]
