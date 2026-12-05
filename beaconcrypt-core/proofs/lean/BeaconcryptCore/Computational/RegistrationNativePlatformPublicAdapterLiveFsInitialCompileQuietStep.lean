-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileView
/-! Refused initial challenge attempts and direct live reads retain the exact source state while updating only their prescribed private metadata. Their client views preserve the selected opening and source ordinal; allowed reads record the full optional reply once. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations]
variable {n :Nat} {KemSK P R A :Type}
variable {I E Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)

variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
local notation "Knowledge" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State (n := n) configuration created credential

local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential
local notation "State" => Knowledge × Bool
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)


local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
local notation "Receipts" => List (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace.Receipt source KemSK)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The original refused challenge poststate changes only its public attempt and API history tick. -/
noncomputable def refusedAfter (session : Nat) (left right : Slice U8)
    (before : Knowledge) (receipts : Receipts) : Knowledge :=
  ((before.1.1, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.refuseChallenge session left right
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceObjects configuration created credential before.1.1)
    before.1.2.1, before.1.2.2), receipts)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The exact direct-read source update keeps its actual reply and source-prefix read receipt. -/
noncomputable def readAfter (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (reply : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK))
    (before : Knowledge) (receipts : Receipts) : Knowledge :=
  ((before.1.1,
    { before.1.2.1 with
      history := RegistrationNativePlatformPublicAdapterLiveDisclosure.note request reply before.1.2.1.history
      reads := before.1.2.1.reads ++ [RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.receipt
        (fun previous => previous.2) request reply
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.basePhysical configuration created credential before.1.1).backend.2,
          before.1.2.1.history)]
      transcript := before.1.2.1.transcript ++ [⟨.inr request, reply⟩] }, before.1.2.2), receipts)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Refusal has exactly the initial client's single history tick and both-alternative public receipt. -/
theorem refused_view_step (session : Nat) (left right : Slice U8)
    (before : Knowledge) (receipts : Receipts) (flag : Bool) :
    view configuration created credential (refusedAfter configuration created credential session left right before receipts, flag) =
      refuseChallenge session left right (view configuration created credential (before, flag)) := rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every optional read reply is recorded once while retaining source count and selected dispatch. -/
theorem read_view_step (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (reply : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK))
    (before : Knowledge) (receipts : Receipts) (flag : Bool) :
    view configuration created credential (readAfter configuration created credential request reply before receipts, flag) =
      { view configuration created credential (before, flag) with
        lower := RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead request reply
          (view configuration created credential (before, flag)).lower } := rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Refusal cannot erase or fabricate the actual selected/frozen/clock linkage. -/
theorem capture_refusedAfter (session : Nat) (left right : Slice U8)
    (before : Knowledge) (receipts : Receipts) (held : Capture configuration created credential before) :
    Capture configuration created credential (refusedAfter configuration created credential session left right before receipts) := held

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A direct read retains the actual selected/frozen/clock linkage. -/
theorem capture_readAfter (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (reply : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK))
    (before : Knowledge) (receipts : Receipts) (held : Capture configuration created credential before) :
    Capture configuration created credential (readAfter configuration created credential request reply before receipts) := held

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refusedAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refusedAfter
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.readAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.readAfter
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refused_view_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.refused_view_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.read_view_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.read_view_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.capture_refusedAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.capture_refusedAfter
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.capture_readAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.capture_readAfter
