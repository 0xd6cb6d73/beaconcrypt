-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResourcesStartup

/-! The public live-forward-secrecy resource certificate. The original root/KEM, supplied-Ready handle and hop, and actual Bool CTX clauses are unchanged. Decision 1375 adds the separate actual startup, Prepared and outer sampler bills as a fifth top-level conjunct, outside all slot/Ready quantifiers. Only the previously approved resource-cost premises are used; no caller execution certificate, exported intrinsic bill or summed whole-run cap is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session Direction LiveRespects depthBound)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)

variable [AdapterServerConstructorPrimitive.Standard]
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)

/-- The five resource clauses, with startup independent of the root-slot and supplied-Ready quantifiers. -/
def Resources (qRead qGenerate qSign qKeygen qEncap : Nat)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps) (target : Session budget) (winning : Bool) : Prop :=
  RootResources (n := n) configuration bounds adversary budget filter guess target winning ∧
  KemResources (n := n) (E := E) (setup := setup) (checks := checks)
    bounds adversary budget filter guess qRead target winning ∧
  HandleResources (n := n) configuration bounds adversary budget filter guess previous
    qRead qGenerate qSign qKeygen qEncap caps target winning ∧
  CtxResources (n := n) configuration bounds adversary budget filter guess
    identityIndex identifier rng previous qRead target winning ∧
  StartupResources (n := n) configuration budget qGenerate qKeygen qEncap

variable (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
variable (allocation : ∀ buffer capacity, configuration.allocateJoin buffer capacity = configuration.reserveFrame capacity.val)
variable (qGenerate qSign qKeygen qEncap : Nat)
variable (generation : source.generate.IsTotalQueryBound qGenerate)
variable (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
variable (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
variable (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
  (setup.kem.encaps key)).IsTotalQueryBound qEncap)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
variable (registrationBound : ∀ previous, (configuration.reserveRegistration.run previous).IsTotalQueryBound caps.registration)
variable (peerBound : ∀ previous, (configuration.reservePeer.run previous).IsTotalQueryBound caps.peer)
variable (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
variable (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet)
include allocation generation signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound

theorem resources (qRead : Nat)
    (bounded : ∀ publication, LiveRespects .P budget qRead (adversary publication)) :
    ∀ (target : Session budget) (winning : Bool),
      Resources (n := n) configuration bounds adversary budget filter guess identityIndex identifier rng previous
        qRead qGenerate qSign qKeygen qEncap caps target winning := by
  intro target winning
  constructor
  · exact root_resources (n := n) configuration bounds adversary budget filter guess qRead bounded target winning
  constructor
  · exact kem_resources (n := n) (E := E) (setup := setup) (checks := checks)
      bounds adversary budget filter guess qRead bounded target winning
  constructor
  · exact handle_resources (n := n) (configuration := configuration) (bounds := bounds) (adversary := adversary)
      (budget := budget) (filter := filter) (guess := guess) (previous := previous)
      (caps := caps) (allocation := allocation) (qGenerate := qGenerate) (qSign := qSign)
      (qKeygen := qKeygen) (qEncap := qEncap) (signing := signing) (keygenBound := keygenBound)
      (encapBound := encapBound) (functional := functional) (registrationBound := registrationBound)
      (peerBound := peerBound) (bytesBound := bytesBound) (packetsBound := packetsBound)
      qRead bounded target winning
  constructor
  · exact ctx_resources (n := n) configuration bounds adversary budget filter guess
      identityIndex identifier rng previous qRead bounded target winning
  exact startup_resources (n := n) (configuration := configuration) (budget := budget)
    (qGenerate := qGenerate) (qKeygen := qKeygen) (qEncap := qEncap)
    (generation := generation) (keygenBound := keygenBound) (encapBound := encapBound)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.Resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.Resources

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.Resources excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.root_resources,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.kem_resources,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.handle_resources,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.ctx_resources,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.startup_resources]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.resources

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.resources includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.root_resources,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.kem_resources,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.handle_resources,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.ctx_resources,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.startup_resources]
