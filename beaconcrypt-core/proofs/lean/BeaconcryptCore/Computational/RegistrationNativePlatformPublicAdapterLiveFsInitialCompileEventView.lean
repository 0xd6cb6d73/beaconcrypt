-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileWitnessView
/-! The private initial client computes the original pre-Build public J, exact deterministic source witness and complete cumulative initial freshness. The event does not depend on successful Build or Finish. -/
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

local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation
  (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
local notation "actualSide" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.side setup checks rootImplementation

open Classical in
/-- Original J depends on the frozen public designation prefix and actual retained token presence only. -/
noncomputable def clientJ (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (before : ClientState n source KemSK) : Bool :=
  before.selected.any fun dispatch => decide (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.PublicJ crypto
    (RegistrationNativeWire.ledgerCodec wire) ⟨dispatch.session,
      (RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot dispatch.opening dispatch.session).isSome, dispatch.publicBefore⟩)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The concrete initial client retains exactly the original pre-Build J Boolean. -/
theorem client_j_view (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (before : Knowledge) (flag : Bool) (held : Linked configuration created credential before) :
    clientJ crypto wire (view configuration created credential (before, flag)) =
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible crypto (RegistrationNativeWire.ledgerCodec wire)
        before.1.2.1.initial := by
  rcases held.1 with absent | ⟨dispatch, clock, frozen, payload, picked, timed, stored, session, ordinal, objects, opened⟩
  · change before.1.2.1.initial.selected = none ∧ _ at absent
    simp only [clientJ, view, selectedView, RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible, absent.1]
    rfl
  · change before.1.2.1.initial.selected = some dispatch at picked
    change before.1.2.1.clock = some clock at timed
    change before.1.2.2 = some frozen at stored
    simp only [clientJ, view, selectedView, picked, stored, timed, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
      RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible, Option.any_some]
    rw [frozen_token_root configuration created credential frozen dispatch.session]
    apply decide_eq_decide.mpr
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.publicTarget,
      RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch.target, objects, Option.isSome_map] using
      (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.J_public crypto (RegistrationNativeWire.ledgerCodec wire) dispatch.target).symm

open Classical in
/-- Initial eligibility uses the original J, the concrete actual witness and the entire cumulative read history. -/
noncomputable def clientEligible (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (before : ClientState n source KemSK) : Bool :=
  clientJ crypto.crypto wire before && decide (∃ w, clientWitness crypto wire budget before = some w ∧
    RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.InitialFresh w before.lower.history)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete client eligibility Boolean equals the unchanged original physical F39 event. -/
theorem client_eligible_view {Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (value : Value) (before : Knowledge) (flag : Bool)
    (held : Linked configuration created credential before) :
    clientEligible crypto wire budget (view configuration created credential (before, flag)) =
      RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible crypto wire budget
        (RegistrationNativePlatformPublicAdapterSourceRuntime.embed (value, physical configuration created credential before)) := by
  rw [clientEligible, client_j_view configuration created credential crypto.crypto wire before flag held,
    client_witness_view configuration created credential crypto wire budget before flag held]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible,
    RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.witness, physical,
    RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.witness_joined]
  rfl

/-- Initial client correctness keeps the original hidden bit and returned application answer. -/
noncomputable def clientEligibleCorrect {Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (guess : Value → Bool) (bit : Bool) (value : Value) (before : ClientState n source KemSK) : Bool :=
  clientEligible crypto wire budget before && decide (guess value = bit)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete client winning Boolean equals the original physical event and its original correctness decision. -/
theorem client_correct_view {Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (guess : Value → Bool) (bit : Bool) (value : Value)
    (before : Knowledge) (flag : Bool) (held : Linked configuration created credential before) :
    clientEligibleCorrect crypto wire budget guess bit value (view configuration created credential (before, flag)) =
      RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligibleCorrect crypto wire budget guess bit
        (RegistrationNativePlatformPublicAdapterSourceRuntime.embed (value, physical configuration created credential before)) := by
  rw [clientEligibleCorrect, client_eligible_view configuration created credential crypto wire budget value before flag held]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientJ

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_j_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_j_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientEligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientEligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_eligible_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_eligible_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientEligibleCorrect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientEligibleCorrect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_correct_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_correct_view
