-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileCallbacks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual
/-! The source-derived initial client view projects only actual current and frozen source data. A selected receipt uses the frozen native opening and frozen root log. The original initial public transcript and cumulative read history are kept separate from the unused ordinary-record ledger. A local capture condition identifies reachable selected/clock/frozen triples. -/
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

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Capture only the exact frozen pre-Build native opening, public receipt and source clock. -/
noncomputable def selectedView (before : Knowledge) : Option (Dispatch n source) := do
  let dispatch ← before.1.2.1.initial.selected
  let frozen ← before.1.2.2
  let clock ← before.1.2.1.clock
  pure ⟨dispatch.session, dispatch.left, dispatch.right, dispatch.bit,
    RegistrationNativeKemServerState.project frozen.1.1.1.1,
    RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.roots frozen.2,
    dispatch.publicBefore, clock.apiPosition, clock.sourceOrdinal⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The executable initial view keeps the original initial transcript and history while the unrelated record ledger remains empty. -/
noncomputable def view (before : State) : ClientState n source KemSK :=
  ⟨⟨RegistrationNativeLedger.empty,
      RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf configuration created credential before.1.1.1,
      [], before.1.1.2.1.history, before.2⟩,
    selectedView configuration created credential before.1, before.1.1.2.1.initial.transcript,
    before.1.1.2.1.initial.application,
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.1.1.1.1.2).position⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual root-aware service backend and collector are projected forward from the same current source state. -/
noncomputable def sideOf (before : State) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before.1.1.1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- An actual selected source challenge has both its frozen source carrier and its dispatch clock. -/
def Capture (before : Knowledge) : Prop :=
  before.1.2.1.initial.selected.isSome = true →
    before.1.2.2.isSome = true ∧ before.1.2.1.clock.isSome = true

/-- The literal production query, augmented only by a private sticky stop flag. -/
noncomputable def sourceHandler (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) :
    QueryImpl Combined (StateT State ProbComp) := fun query before =>
  match query with
  | .inr request =>
    if policy before.1.1.2.1.initial.transcript
      (RegistrationNativePlatformPublicAdapterLiveFsServerView.opening configuration created credential before.1.1.1) request then
      pure (none, before.1, true)
    else (fun result => (result.1, result.2, before.2)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler
        configuration created credential correct serverKid bounds bit)
        (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.production
          (source := source) (KemSK := KemSK) (.inr request))).run before.1
  | .inl query => (fun result => (result.1, result.2, before.2)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler
        configuration created credential correct serverKid bounds bit)
        (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.production
          (source := source) (KemSK := KemSK) (.inl query))).run before.1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.selectedView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.selectedView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.sideOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.sideOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Capture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.Capture
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.sourceHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.sourceHandler
