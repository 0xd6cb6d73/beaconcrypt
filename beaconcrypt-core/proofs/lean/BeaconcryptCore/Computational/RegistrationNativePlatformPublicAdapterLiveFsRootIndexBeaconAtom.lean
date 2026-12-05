-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-! The unchanged Beacon case of tested-root tag coverage follows from the actual product provenance and the exact tagged-uniform/log projections. The early KEM leaf resolves ordering without an eligibility change. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom (ciphertextOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (libClient productRun)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (decisionG projC)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (headKind headTag taggedKind)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (logged uniformRun)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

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
variable (budget : PqxdhDeploymentInterface.Budget)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)

local notation "startup" => RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source


/-- The original logged-uniform Beacon tag and membership conclusion. -/
def BeaconCover : Prop :=
  ∀ packet ∈ support startup, ∀ ready, packet.val.1.ready = some ready → ∀ σ w,
    ∀ z ∈ support (uniformRun (logged (taggedKind (n := n) configuration bounds adversary budget filter guess previous ready σ w))),
      z.1.1.1 = true → z.1.2 = some .beacon → ∃ m, z.1.1.2 = some m ∧ m ∈ z.2

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual eligible or winning Beacon outcome names a coordinate in its own root-query log. -/
theorem beacon_cover : BeaconCover (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous := by
  intro packet _hpacket ready returned σ winning point supported won beacon
  obtain ⟨prepared, hprepared, tagged, htagged, projected⟩ := kind_point (n := n) configuration bounds adversary budget filter guess previous
    ready σ winning point supported
  rw [projected] at won beacon
  obtain ⟨candidate, roots, product, hproduct, valueEq, clientEq⟩ := product_tagged (n := n) configuration identityIndex identifier rng bounds adversary budget previous
    packet ready returned σ prepared hprepared tagged htagged
  have present := RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.beacon_product_cover configuration objects ensureInit serverEd
    identityIndex identifier rng bounds adversary budget filter guess previous packet ready returned σ prepared hprepared candidate roots product hproduct winning
    (by rw [valueEq, clientEq]; exact won) (by rw [clientEq]; exact beacon)
  rw [clientEq] at present
  cases found : headTag tagged.1.2.1 with
  | none => simp only [found, Option.isSome_none, Bool.false_eq_true] at present
  | some coordinate =>
    have selected : point.1.1.2 = some coordinate := by rw [projected]; exact found
    exact ⟨coordinate, selected, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.kind_tags_logged
      configuration bounds adversary budget filter guess previous ready σ winning point supported coordinate selected⟩
end Source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.BeaconCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.BeaconCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.beacon_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.beacon_cover

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.beacon_cover includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.beacon_product_cover,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.kind_point,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.product_tagged,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.kind_tags_logged]
