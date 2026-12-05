-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringInvariant
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRefusal
/-! The generic lowering needs only an address exclusion for locally refused KEM reveals. The concrete original stop policy derives it from source roster alignment. -/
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





open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead (answer revealKem)
open RegistrationNativePlatformPublicAdapterLiveFsKemInterface (kemLive)
open RegistrationNativePlatformPublicAdapterLiveFsClientStopRule (clientStop)

/-- A refused pool address is never requested by an unfiltered live KEM read on a reachable coupling state. -/
def Unreached (policy : Policy n source) (refused : Option Nat) : Prop :=
  ∀ before : Record × Bool, Inv configuration created credential before →
    ∀ (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source),
      (RegistrationNativeKemServerState.project
        (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf configuration created credential before.1.2)).beacons[index]? = some owner →
      kemLive owner = true →
      policy before.1.1.ledger.transcript
        (RegistrationNativeKemServerState.project
          (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf configuration created credential before.1.2)) (.beacon index .kem) = false →
      refused ≠ some owner.kemHandle

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- An address-only exclusion makes local refusal observationally identical to the literal unrestricted answer. -/
theorem answer_allowed (policy : Policy n source) (refused : Option Nat)
    (unreached : Unreached configuration created credential policy refused)
    (before : Record × Bool) (held : Inv configuration created credential before)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (quiet : policy before.1.1.ledger.transcript
      (RegistrationNativeKemServerState.project
        (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf configuration created credential before.1.2)) request = false) :
    answer (KemSK := KemSK) created credential refused request
      (RegistrationNativeKemServerState.project
        (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf configuration created credential before.1.2)) =
    answer created credential none request
      (RegistrationNativeKemServerState.project
        (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf configuration created credential before.1.2)) := by
  cases request
  all_goals try rfl
  case beacon index field =>
    cases field
    all_goals try rfl
    case kem =>
      cases found : (RegistrationNativeKemServerState.project
        (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf configuration created credential before.1.2)).beacons[index]? with
      | none => simp [answer, found]
      | some owner =>
        cases live : kemLive owner with
        | false => simp [answer, found, live]
        | true =>
          have forbidden := unreached before held index owner found live quiet
          simp [answer, found, live, revealKem, forbidden]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The original stopped policy internally excludes the selected address on every allowed actual read. -/
theorem refused_unreached {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) :
    Unreached (n := n) configuration created credential (clientStop created credential target) (some target.2.val) := by
  intro before held index owner found live quiet
  have aligned := held.1.2.1.1
  have handle := aligned.2 index owner found
  intro same
  have selected : index = target.2.val := handle.symm.trans (Option.some.inj same).symm
  subst index
  simp [clientStop, found, live] at quiet
  exact quiet selected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.Unreached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.Unreached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.answer_allowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.answer_allowed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.refused_unreached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.refused_unreached
