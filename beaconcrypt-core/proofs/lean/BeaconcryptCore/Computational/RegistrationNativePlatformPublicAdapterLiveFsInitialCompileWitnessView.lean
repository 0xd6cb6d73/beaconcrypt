-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileTargetProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessRoster
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents
/-! The initial client computes its deterministic witness from the actual retained masked opening, public designation prefix and ordered public owner keys. Frozen source projection laws retain the exact token root and physical KEM row order. -/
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

local notation "Frozen" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The frozen masked token root is exactly the root of its actual retained source token. -/
theorem frozen_token_root (frozen : Frozen) (session : Nat) :
    RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot
      (RegistrationNativeKemServerState.project frozen.1.1.1.1) session =
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.sourceObjects configuration created credential frozen).tokens session).map
      (fun token => token.registration.agreement.root) := by
  exact (RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.token_projection
    configuration.view configuration.views setup.joint created credential
    frozen.1.1.1 frozen.1.2.base session (fun token => token.agreement.root)).symm

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete frozen physical public-key list is the same ordered masked owner roster, including duplicate keys. -/
theorem frozen_keys (frozen : Frozen)
    (aligned : RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.Aligned setup frozen.1.1.1.1) :
    (RegistrationNativePlatformPublicAdapterSourceEvents.store
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential frozen)).backend.1.pool.keys.map Prod.fst =
    (RegistrationNativeKemServerState.project frozen.1.1.1.1).beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.physical_pool,
    RegistrationNativePlatformPublicAdapterLiveFsClientWitnessRoster.keys_aligned setup frozen.1.1.1.1 aligned]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual frozen source owner bound equals the retained masked owner roster length. -/
theorem frozen_owner_count (frozen : Frozen) :
    (RegistrationNativePlatformPublicAdapterSourceEvents.store
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential frozen)).nextOwner =
    (RegistrationNativeKemServerState.project frozen.1.1.1.1).beacons.length := frozen.1.2.base.ownerCount

open Classical in
/-- Decode the initial witness from the actual private masked opening and original public designation receipts alone. -/
noncomputable def clientWitness (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (before : ClientState n source KemSK) :
    Option (RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Witness budget) := do
  let dispatch ← before.selected
  let root ← RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot dispatch.opening dispatch.session
  let transcript := RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix dispatch.publicBefore
  let accept ← RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire transcript dispatch.session
  let publicKey ← RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto.crypto
    (RegistrationNativeWire.ledgerCodec wire) transcript dispatch.session
  let creation ← (dispatch.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic).findIdx? fun key => decide (key = publicKey)
  if creation < dispatch.opening.beacons.length then
    if acceptFits : accept < budget.accept then
      if creationFits : creation < budget.capacity then
        some ⟨(⟨accept, acceptFits⟩, ⟨creation, creationFits⟩), dispatch.session, creation, root,
          RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialBlocks crypto root⟩
      else none
    else none
  else none

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The concrete masked client decoder is the original physical decoder under the actual maintained frozen opening. -/
theorem client_witness_view (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (before : Knowledge) (flag : Bool)
    (held : Linked configuration created credential before) :
    clientWitness crypto wire budget (view configuration created credential (before, flag)) =
    RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode crypto wire budget
      before.1.2.1.initial before.1.2.1.clock before.1.1.1.2 := by
  rcases held.1 with absent | ⟨dispatch, clock, frozen, payload, picked, timed, stored, session, ordinal, objects, opened⟩
  · change before.1.2.1.initial.selected = none ∧ _ at absent
    simp only [clientWitness, view, selectedView, RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode, absent.1]
    rfl
  · change before.1.2.1.initial.selected = some dispatch at picked
    change before.1.2.1.clock = some clock at timed
    change before.1.2.2 = some frozen at stored
    simp only [clientWitness, view, selectedView, picked, stored, timed, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    change RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.openingAt clock.sourceOrdinal before.1.1.1.2 = _ at opened
    simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode, picked,
      Option.bind_eq_bind, Option.bind_some, opened, session, and_self, ite_true]
    rw [objects, frozen_keys configuration created credential frozen (held.2.2 frozen stored),
      frozen_owner_count configuration created credential frozen,
      frozen_token_root configuration created credential frozen dispatch.session]
    exact Option.bind_map

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.frozen_token_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.frozen_token_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.frozen_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.frozen_keys

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.frozen_owner_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.frozen_owner_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientWitness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_witness_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_witness_view
