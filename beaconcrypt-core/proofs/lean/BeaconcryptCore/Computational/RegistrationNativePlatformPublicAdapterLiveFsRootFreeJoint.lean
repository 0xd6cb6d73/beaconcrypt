-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint
/-! The observed low callback is coupled to the actual root-joint source callback, including its original private trace and Book. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeJoint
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

/-- A low callback's observation is the newly collected fixed-reply suffix of the same actual root-joint transition. -/
theorem joint_low (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ordinal : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential) :
    ((side setup checks rootImplementation (.inl (.inl (ordinal, query)))).run (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before)) =
      (fun result => ((result.1, newObs (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before).2
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential result.2).2), RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential result.2)) <$>
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before := by
  simp only [side, StateT.run]
  change (fun result => ((result.1, newObs (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before).2 result.2.2), result.2)) <$>
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks rootImplementation query).run
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before)) = _
  rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_source setup checks rootImplementation query]
  change (fun result => ((result.1, newObs (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before).2 result.2.2), result.2)) <$>
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootHandler configuration created credential query).run (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before) = _
  rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_root configuration created credential correct query before]
  simp only [Functor.map_map]
  rfl
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeJoint
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeJoint.joint_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeJoint.joint_low
