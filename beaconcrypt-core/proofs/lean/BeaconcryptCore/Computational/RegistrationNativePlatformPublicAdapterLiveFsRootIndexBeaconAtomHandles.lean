-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandlesStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandlesLive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandlesPhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomRoster
/-! Actual startup and every reached callback derive the owner handle and real pool row for LIVE and combined initial/read source executions. No equality of public keys is used as an owner identifier. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
section Source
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
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable {Value : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)

local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared
local notation "WorldM" => StateT (PqxdhRecordLiftWorld.State n) ProbComp

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual live owner has its own real KEM row at the same reached state. -/
theorem live_owner_row :
    ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ σ : Session, ∀ prepared : Prepared KemSK,
      ∀ candidate roots, ∀ r ∈ support (RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.libClient
        configuration bounds adversary budget previous ready σ prepared candidate roots),
      ∀ (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source), r.2.1.1.1.1.1.beacons[index]? = some owner →
      ∃ pair, r.2.1.1.1.2.1.1.keys[owner.kemHandle]? = some pair ∧ pair.1 = owner.kemPublic := by
  intro packet ready returned σ prepared candidate roots r hr index owner found
  exact valid_row _ _ (live_handles configuration objects ensureInit serverEd identityIndex identifier rng
    bounds adversary budget previous packet ready returned σ prepared candidate roots r hr) index owner found

include objects ensureInit serverEd in
/-- Actual initialized combined execution derives the current owner's exact row and generated-pair receipt. -/
theorem initial_owner_row (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
    (result : Value × RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.State
      (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler configuration ready.initial.created ready.initial.credential bit)
      work).run (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (found : result.2.1.1.1.1.1.1.1.beacons[index]? = some owner) :
    owner.kemHandle = index ∧ ∃ pair, result.2.1.1.1.1.1.1.1.pool.keys[index]? = some pair ∧ pair.1 = owner.kemPublic ∧
      pair ∈ support (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen) := by
  have maintained := initialized_handles configuration objects ensureInit serverEd identityIndex identifier rng previous
    packet ready returned bit work result supported
  exact RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.owner_row setup _ maintained.1 index owner found

include objects ensureInit serverEd in
/-- The actual frozen pre-Build state has the same derived owner/handle and generated-row property. -/
theorem frozen_owner_row (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready)
    (bit : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
    (result : Value × RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.State
      (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler configuration ready.initial.created ready.initial.credential bit)
      work).run (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.start
        configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (frozen : RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.Base
      (n := n) configuration ready.initial.created ready.initial.credential)
    (selected : result.2.1.1.2.2 = some frozen)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (found : frozen.1.1.1.1.beacons[index]? = some owner) :
    owner.kemHandle = index ∧ ∃ pair, frozen.1.1.1.1.pool.keys[index]? = some pair ∧ pair.1 = owner.kemPublic ∧
      pair ∈ support (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen) := by
  have maintained := initialized_handles configuration objects ensureInit serverEd identityIndex identifier rng previous
    packet ready returned bit work result supported
  exact RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.owner_row setup _ (maintained.2 frozen selected) index owner found

end Source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.live_owner_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.live_owner_row

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.initial_owner_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.initial_owner_row

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.frozen_owner_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.frozen_owner_row
