-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformOwnerInvariants
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeExecution
/-! The actual caller-RNG initializer establishes generated-row ownership and scalar/prekey coherence. Its exact original Native.start support is obtained from the same physical startup packet and individual constructor contracts; no initial owner or whole-run assumption is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersStartup
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)




variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)



include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The original physical startup packet has the same actual Native.start marginal and therefore the original generated-owner invariants. -/
theorem initialized (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) :
    RegistrationNativePlatformOwnerInvariants.Holds setup ready.initial.state := by
  have erased : packet.val ∈ support (Subtype.val <$>
      RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n) setup configuration.generator configuration.view
        previous identityIndex identifier rng) := by
    rw [RegistrationNativePlatformPublicAdapterInitializationPhysical.source_erasure]
    exact packet.property
  rw [support_map] at erased
  obtain ⟨attached, sampled, same⟩ := erased
  have identical : attached = packet := Subtype.ext same
  rw [identical] at sampled
  have native : some ready.initial ∈ support ((fun packet => AdapterServerConstructorRunner.nativeView packet.val.1) <$>
      RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n) setup configuration.generator configuration.view
        previous identityIndex identifier rng) := by
    rw [support_map]
    refine ⟨packet, sampled, ?_⟩
    simp only [AdapterServerConstructorRunner.nativeView, returned, Option.map_some]
  rw [RegistrationNativePlatformPublicAdapterInitializationPhysical.native setup configuration.generator configuration.view
    configuration.views objects ensureInit serverEd configuration.mlGeneration configuration.edGetter configuration.mlGetter
    previous identityIndex identifier rng] at native
  exact ⟨RegistrationNativeKemBirthRun.start_holds setup source ensureInit identityIndex identifier ready.initial native,
    RegistrationNativePrekeyCoherence.start setup ensureInit identityIndex identifier ready.initial native⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersStartup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersStartup.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersStartup.initialized
