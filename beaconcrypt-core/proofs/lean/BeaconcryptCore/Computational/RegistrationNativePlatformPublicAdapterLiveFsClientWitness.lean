-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordOrigins
/-! Exact equality of source and masked-client witness computations under maintained snapshot invariants. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitness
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

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessLink
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History)
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Trace (n := n) configuration created credential

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The same tested snapshot and occurrence determine the original and client witnesses. -/
theorem witness_view (budget : Budget) {Value : Type} (value : Value × RegistrationNativeLedger.State)
    (trace : Trace) (history : History source KemSK)
    (valid : ∀ snapshot ∈ trace.2,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.Valid configuration created credential snapshot.before)
    (aligned : ∀ snapshot ∈ trace.2, RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.Aligned setup
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.native configuration created credential snapshot)) :
    RegistrationNativePlatformPublicAdapterLiveFsWitness.witness configuration created credential budget value trace history =
      clientWitness setup.source budget value (trace.2.map (viewSnapshot configuration created credential)) history := by
  cases snapshots : trace.2 with
  | nil => simp [RegistrationNativePlatformPublicAdapterLiveFsWitness.witness, clientWitness, snapshots]
  | cons snapshot rest =>
    have validSnapshot := valid snapshot (by simp [snapshots])
    have alignedSnapshot := aligned snapshot (by simp [snapshots])
    cases present : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel configuration created credential snapshot with
    | none =>
      have missing := (RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView.kernel_view
        configuration created credential snapshot).symm.trans present
      simp [RegistrationNativePlatformPublicAdapterLiveFsWitness.witness, clientWitness, snapshots,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected, present, missing]
    | some current =>
      obtain ⟨origin, chosen, _, _⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.lookup
        configuration created credential snapshot validSnapshot current present
      have viewed := (RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView.kernel_view
        configuration created credential snapshot).symm.trans present
      have originAt := origin_view configuration created credential snapshot origin current chosen
      have linked := link_view configuration created credential value.2.ledger.transcript snapshot validSnapshot alignedSnapshot origin current chosen
      simp [RegistrationNativePlatformPublicAdapterLiveFsWitness.witness, clientWitness, snapshots,
        chosen, viewed, originAt, linked, info, blocked_info]
      rfl

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- Every actual initialized stopped record execution has the exact same witness computed from its masked snapshots; the needed source invariants are derived internally. -/
theorem witness_client (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (returned : packet.val.1.ready = some ready)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value)
    (result : Value × (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n)
      configuration ready.initial.created ready.initial.credential × Bool))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped
      configuration ready.initial.created ready.initial.credential correct target ready.initial.public.serverKeyId bounds .P) work).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false)))
    (history : History source KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsWitness.witness configuration ready.initial.created ready.initial.credential
      budget (result.1, result.2.1.1) result.2.1.2 history =
      clientWitness setup.source budget (result.1, result.2.1.1)
        (result.2.1.2.2.map (viewSnapshot configuration ready.initial.created ready.initial.credential)) history := by
  let initial := RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
    identityIndex identifier rng previous packet ready returned
  have prior := RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.initial_inv
    (configuration := configuration) (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd)
    (identityIndex := identityIndex) (identifier := identifier) (rng := rng)
    correct previous packet ready returned bounds
  have held := RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.program
    configuration ready.initial.created ready.initial.credential correct target ready.initial.public.serverKeyId bounds
      work (initial, false) result prior supported
  exact witness_view configuration ready.initial.created ready.initial.credential budget
    (result.1, result.2.1.1) result.2.1.2 history held.1.1.2 held.2.2.2

#guard_full_output_values witness_view includes [
  RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView.kernel_view,
  RegistrationNativePlatformPublicAdapterLiveFsClientWitnessLink.origin_view,
  RegistrationNativePlatformPublicAdapterLiveFsClientWitnessLink.link_view,
  RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blocked_info]

#guard_full_output_values witness_client includes [witness_view,
  RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.program,
  RegistrationNativePlatformPublicAdapterLiveFsClientWitnessStopped.initial_inv]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitness.witness_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitness.witness_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitness.witness_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitness.witness_client
