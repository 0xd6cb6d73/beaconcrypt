-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
/-! The control's original native startup is factored at its genuine sampled identity boundary. The same counted World then runs the literal source Server initialization and pin-hash action, preserving its additional ROM draw, all counters and cache. No initialized state or sampler witness is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
open PqxdhSecretInputKdf (HmacSha512)
variable (hmac : HmacSha512)
variable {n : Nat} {A : Type}

/-- Counting a pure original primitive does not modify the source World or its counters. -/
theorem sampled_pure (value : A) :
    PqxdhRecordLiftWorld.sampled (n := n) (pure value) = pure value := by
  funext before
  simp only [PqxdhRecordLiftWorld.sampled, simulateQ_pure, StateT.run_pure, pure_bind]
  rfl

/-- Successful primitive initialization retains the literal original identity sampler. -/
theorem ed_core : AdapterServerConstructorStartup.edCore ensureInit = some <$> PqxdhJointIdentity.sampleSeed := by
  simp only [AdapterServerConstructorStartup.edCore, ensureInit, StateT.run_pure, pure_bind, ite_true]

/-- Mapping the original source draw preserves its exact counted World. -/
theorem sampled_map {B : Type} (observe : A → B) (work : ProbComp A) :
    PqxdhRecordLiftWorld.sampled (n := n) (observe <$> work) =
      observe <$> PqxdhRecordLiftWorld.sampled work := by
  funext before
  change (PqxdhRecordLiftWorld.sampled (observe <$> work)).run before =
    (observe <$> PqxdhRecordLiftWorld.sampled work).run before
  rw [StateT.run_map]
  exact RegistrationNativeKemReferenceWorld.sampled_map work observe before

/-- The exact Server startup key computation keeps the actual seed and owned ML credential together with the entire counted World. -/
theorem keys : AdapterServerConstructorStartup.keys (n := n) source ensureInit =
    (fun seed => some (⟨seed, credential⟩ : AdapterServerConstructorJoint.Prepared source)) <$>
      PqxdhRecordLiftWorld.sampled PqxdhJointIdentity.sampleSeed := by
  unfold AdapterServerConstructorStartup.keys
  rw [ed_core, sampled_map]
  simp only [bind_map_left]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.generated, sampled_pure]
  simp only [map_pure, Option.map_some, bind_pure_comp]

/-- The complete original native constructor samples its actual seed, then runs its unchanged source installation and ROM pin computation on the same counted World. -/
theorem startup : RegistrationNativeExperiment.start (n := n) (setup hmac) source ensureInit 0 0#u64 = (do
    let generated ← (PqxdhRecordLiftWorld.sampled (n := n) PqxdhJointIdentity.sampleSeed).run PqxdhRecordLiftWorld.initial
    Prod.fst <$> (AdapterServerConstructorStartup.finish (setup hmac) source 0 0#u64
      (⟨generated.1, credential⟩ : AdapterServerConstructorJoint.Prepared source)).run generated.2) := by
  rw [AdapterServerConstructorStartup.native, keys]
  simp only [StateT.run_map, bind_map_left]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal.sampled_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal.sampled_pure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal.ed_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal.ed_core
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal.sampled_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal.sampled_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal.keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal.keys
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal.startup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal.startup
