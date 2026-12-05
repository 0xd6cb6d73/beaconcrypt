-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRootHopAt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic
/-! The original physical initial-payload game reaches uniform roots under the same startup sample, with zero failure loss and the actual successful branch losses averaged over that sample. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
local notation "startup" => RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}

/-- Uniform roots run after the same physical constructor, keeping its original false failure branch. -/
noncomputable def initialRootUniform (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (bit winning : Bool) : ProbComp Bool := do
  let packet ← startup
  match packet.val.1.ready with
  | none => pure false
  | some ready =>
    initialUniformRootAt configuration ready.initial.created ready.initial.credential
      budget target winning (guess ready.initial.public) bit (adversary ready.initial.public)
      (RegistrationNativeKemServerState.project ready.initial.state, previous)

/-- Failed startup pays zero; the same successful packet pays its concrete KEM, Extract and Expand losses. -/
noncomputable def initialLossAt (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (bit winning : Bool) (packet : Packet) : ENNReal :=
  match packet.val.1.ready with
  | none => 0
  | some ready =>
    initialLossAtSide configuration ready.initial.created ready.initial.credential
      budget target winning (guess ready.initial.public) bit (adversary ready.initial.public)
      (RegistrationNativeKemServerState.project ready.initial.state, previous)
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.emptyBook

/-- The total initial root loss is exactly the original startup expectation of the actual per-packet loss. -/
noncomputable def initialRootLoss (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (bit winning : Bool) : ENNReal :=
  ∑' packet, Pr{let selected ← startup}[selected = packet] *
    initialLossAt configuration identityIndex identifier rng previous budget adversary guess target bit winning packet

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
set_option backward.isDefEq.respectTransparency false in
/-- The actual per-bit initial-payload game reaches uniform roots with only the original startup-averaged root-hop loss. -/
theorem initial_root_distance
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects budget qRead (adversary publication))
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit winning : Bool) :
    ENNReal.ofReal ((liveInitialGame (n := n) configuration objects ensureInit serverEd identityIndex identifier rng previous
      budget target winning guess bit adversary).boolDistance
      (initialRootUniform (n := n) configuration identityIndex identifier rng previous budget adversary guess target bit winning)) ≤
      initialRootLoss (n := n) configuration identityIndex identifier rng previous budget adversary guess target bit winning := by
  unfold liveInitialGame initialRootUniform initialRootLoss
  apply RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average
  intro packet _supported
  rcases packet with ⟨⟨⟨constructor, choice⟩, world⟩, possible⟩
  cases choice with
  | none => simp [initialLossAt]
  | some ready =>
    dsimp only
    have pool := (RegistrationNativePlatformPublicAdapterInitializationPhysical.ready_shape setup configuration.generator
      configuration.view previous identityIndex identifier rng (⟨constructor, some ready⟩, world) ready possible rfl).2.1
    have bound := initial_side_distance configuration ready.initial.created ready.initial.credential
      budget target winning (guess ready.initial.public) bit (adversary ready.initial.public)
      (RegistrationNativeKemServerState.project ready.initial.state, previous)
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.emptyBook correct functional qRead (bounded ready.initial.public)
    simpa only [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.initial_side,
      RegistrationNativePlatformPublicAdapterArchivalKemNative.project, pool, initialLossAt] using bound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootUniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialLossAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialLossAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initial_root_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initial_root_distance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootUniform includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialUniformRootAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical.sample]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootLoss includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialLossAt, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialLossAtSide]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initial_root_distance includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initial_side_distance,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical.ready_shape]
