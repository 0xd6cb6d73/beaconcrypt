-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlWorld
import BeaconcryptCore.Computational.PqxdhRecordLiftWorldBudget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup
/-! The actual startup seed draw keeps its complete counted source World. Chosen supported seed values are carried through the original finishing action and attached physical packet, rather than replacing a Ready or reducing a complete client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open PqxdhSecretInputKdf (RootOutput)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance]
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
variable {n : Nat}

/-- Exactly32 source byte draws change only the original uniform counter; all other World fields remain the actual incoming fields. -/
def seedWorld (before : PqxdhRecordLiftWorld.State n) : PqxdhRecordLiftWorld.State n :=
  { before with primitive :=
    ({ before.primitive.1 with uniform := before.primitive.1.uniform + 32 }, before.primitive.2) }

/-- The original counted identity sampler is exactly its unchanged seed draw plus the complete reached World. -/
theorem counted_seed (before : PqxdhRecordLiftWorld.State n) :
    (PqxdhRecordLiftWorld.sampled (n := n) PqxdhJointIdentity.sampleSeed).run before =
      (fun seed => (seed, seedWorld before)) <$> PqxdhJointIdentity.sampleSeed := by
  simp only [PqxdhRecordLiftWorld.sampled, StateT.run, PqxdhJointIdentity.sampleSeed, bind_pure_comp]
  have counted : simulateQ PqxdhRecordLiftWorld.countCoin
      ($ᵗ PqxdhJointIdentity.IdentitySeed) before.primitive.1.uniform =
      (fun seed => (seed, before.primitive.1.uniform + 32)) <$> ($ᵗ PqxdhJointIdentity.IdentitySeed) :=
    PqxdhRecordLiftWorldBudget.sample_fixed_bytes 32 before.primitive.1.uniform
  rw [counted]
  simp only [Functor.map_map, seedWorld]

/-- Every particular seed is supported by the SAME original counted sampler and its complete32-draw poststate. -/
theorem supported_seed (before : PqxdhRecordLiftWorld.State n) (seed : RootOutput) :
    (seed, seedWorld before) ∈ support
      ((PqxdhRecordLiftWorld.sampled (n := n) PqxdhJointIdentity.sampleSeed).run before) := by
  rw [counted_seed, support_map]
  exact ⟨seed, mem_support_uniformSample RootOutput, rfl⟩

/-- The unchanged native startup supports an actual initial state with any chosen original identity seed. -/
theorem native_seed_support (seed : RootOutput) :
    ∃ initial : RegistrationNativeExperiment.Initial n Unit control,
      some initial ∈ support (RegistrationNativeExperiment.start (n := n)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
        control RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.ensureInit 0 0#u64) ∧
      initial.created.seed = seed := by
  obtain ⟨result, supported⟩ := OracleComp.support_nonempty
    ((AdapterServerConstructorStartup.finish
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup controlHmac) control 0 0#u64
      (⟨seed, RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.credential⟩ :
        AdapterServerConstructorJoint.Prepared control)).run
      (seedWorld (PqxdhRecordLiftWorld.initial (n := n))))
  obtain ⟨initial, returned, retained, _owned, _owners, _pool, _sessions⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupSuccess.finish
      controlHmac seed _ result supported
  refine ⟨initial, ?_, retained⟩
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedStartup.native controlTag controlHmac,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal.startup controlHmac]
  refine (mem_support_bind_iff _ _ _).mpr
    ⟨(seed, seedWorld (PqxdhRecordLiftWorld.initial (n := n))),
      supported_seed PqxdhRecordLiftWorld.initial seed, ?_⟩
  rw [support_map]
  exact ⟨result, supported, returned⟩

/-- A chosen supported original seed belongs to the SAME actual physical packet's own successful Ready. -/
theorem physical_seed_support (seed : RootOutput) :
    ∃ packet ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.sampler
        (n := n) controlTag controlHmac),
      ∃ ready : AdapterServerConstructorInitialized.Ready n Unit Unit control,
        packet.val.1.ready = some ready ∧ ready.initial.created.seed = seed := by
  let : PublicWrapperPlatform.CryptoOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.cryptography controlTag controlHmac
  let : PublicWrapperPlatform.LocalOperations :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations controlHmac
  let : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
  let : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
  obtain ⟨initial, starting, retained⟩ := native_seed_support (n := n) seed
  let cfg := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
    controlTag controlHmac
  rw [← RegistrationNativePlatformPublicAdapterInitializationPhysical.native (n := n)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
    cfg.generator cfg.view cfg.views RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.objects
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.ensureInit
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverEd controlHmac)
    cfg.mlGeneration cfg.edGetter cfg.mlGetter () 0 0#u64 (), support_map] at starting
  obtain ⟨packet, sampled, projected⟩ := starting
  refine ⟨packet, sampled, ?_⟩
  obtain ⟨ready, returned, same⟩ := Option.map_eq_some_iff.mp projected
  exact ⟨ready, returned,
    (congrArg (fun original : RegistrationNativeExperiment.Initial n Unit control => original.created.seed) same).trans
      retained⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.seedWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.seedWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.counted_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.counted_seed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.supported_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.supported_seed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_seed_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_seed_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_seed_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.physical_seed_support
