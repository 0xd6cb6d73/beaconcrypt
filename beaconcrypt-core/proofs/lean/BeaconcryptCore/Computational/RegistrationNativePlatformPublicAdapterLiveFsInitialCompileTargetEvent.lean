-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileFreshStop
/-! For a fixed initial session coordinate, the client computes precisely the original F39 eligible or winning event and its deterministic target restriction. Its stopped decision additionally retains the explicit sticky-flag check. -/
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
/-- The unchanged physical F39 event restricted to one deterministic session coordinate, with its original failure/default-guess behavior. -/
noncomputable def sourceEvent {Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (guess : Value → Bool) (bit : Bool)
    (output : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Output n source KemSK R P Value) : Bool :=
  (if winning then RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligibleCorrect crypto wire budget guess bit output
    else RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible crypto wire budget output) &&
    decide (∃ w, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.witness crypto wire budget output = some w ∧ w.session = target)

open Classical in
/-- The concrete initial client computes the same eligible or winning event and exact selected session coordinate. -/
noncomputable def clientEvent {Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (guess : Value → Bool) (bit : Bool) (value : Value) (before : ClientState n source KemSK) : Bool :=
  (if winning then clientEligibleCorrect crypto wire budget guess bit value before else clientEligible crypto wire budget before) &&
    decide (∃ w, clientWitness crypto wire budget before = some w ∧ w.session = target)

/-- A stopped initial client keeps its explicit sticky flag in the final decision. -/
noncomputable def clientDecision {Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (guess : Value → Bool) (bit : Bool) (value : Value) (before : ClientState n source KemSK) : Bool :=
  !before.lower.flag && clientEvent crypto wire budget target winning guess bit value before

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- At every actual maintained view the client event equals the original physical sigma-restricted F39 event. -/
theorem client_event_view {Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (guess : Value → Bool) (bit : Bool) (value : Value) (before : Knowledge) (flag : Bool)
    (held : Linked configuration created credential before) :
    clientEvent crypto wire budget target winning guess bit value (view configuration created credential (before, flag)) =
      sourceEvent crypto wire budget target winning guess bit
        (RegistrationNativePlatformPublicAdapterSourceRuntime.embed (value, physical configuration created credential before)) := by
  cases winning with
  | false =>
    simp only [clientEvent, sourceEvent, Bool.false_eq_true, ite_false]
    rw [client_eligible_view configuration created credential crypto wire budget value before flag held,
      client_witness_view configuration created credential crypto wire budget before flag held]
    rfl
  | true =>
    simp only [clientEvent, sourceEvent, ite_true]
    rw [client_correct_view configuration created credential crypto wire budget guess bit value before flag held,
      client_witness_view configuration created credential crypto wire budget before flag held]
    rfl

local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- On the original-read ghost, every eligible or winning outcome for sigma has its stop flag down. -/
theorem ghost_event_unflagged {Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (guess : Value → Bool) (bit : Bool) (value : Value) (before : Knowledge) (flag : Bool)
    (prior : GhostInv configuration created credential target (before, flag))
    (chosen : clientEvent crypto canonical budget target winning guess bit value
      (view configuration created credential (before, flag)) = true) : flag = false := by
  simp only [clientEvent, Bool.and_eq_true, decide_eq_true_eq] at chosen
  obtain ⟨hit, w, found, coordinates⟩ := chosen
  have eligible : clientEligible crypto canonical budget (view configuration created credential (before, flag)) = true := by
    cases winning with
    | false => exact hit
    | true => exact (Bool.and_eq_true_iff.mp hit).1
  simp only [clientEligible, Bool.and_eq_true, decide_eq_true_eq] at eligible
  obtain ⟨_j, actual, actualFound, fresh⟩ := eligible
  have same : actual = w := Option.some.inj (actualFound.symm.trans found)
  cases same
  rw [client_witness_view configuration created credential crypto canonical budget before flag prior.1] at found
  cases flag with
  | false => rfl
  | true => exact False.elim (witnessed_not_fresh configuration created credential crypto budget target before prior.2.1
      w found coordinates fresh (prior.2.2 rfl))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.sourceEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.sourceEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientDecision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientDecision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_event_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_event_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_event_unflagged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ghost_event_unflagged
