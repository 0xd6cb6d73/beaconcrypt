-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
/-! Concrete standard-library constructor leaves and original Server generation for the initialized control. Empty source maps/sets retain their actual logical contents, owned Server objects retain the exact sampled identity, and startup uses the same uniform seed law. No initialized-state or successful-constructor result is supplied as an assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto originalGenerators originalLocal originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.fallback

@[instance_reducible] def beaconStandard : AdapterBeaconConstructorPrimitive.Standard where
  OsError := Unit
  os := generator
  debug := errorInstance.fmtDebugInst

@[instance_reducible] def serverStandard : AdapterServerConstructorPrimitive.Standard where
  edFromSeed _ := .ok (.Err ())
  mldsaFromSeed _ := .ok credential
  edSecretBytes _ := .ok (array 64#usize (List.Vector.replicate 64 0))
  mapWithKey _ _ _ := .ok (fun _ => none)
  setWithKey _ _ := .ok (fun _ => false)
  arcNew value := .ok value

attribute [local instance] beaconStandard serverStandard

noncomputable def objects : AdapterServerConstructorObjects.Leaves views where
  bytes _ := array 64#usize (List.Vector.replicate 64 0)
  known _ := fun _ => none
  replay _ := fun _ => false
  shared := id
  bytes_source _ := rfl
  known_source _ := rfl
  replay_source _ := rfl
  shared_source _ := rfl
  shared_view _ := rfl
  known_empty _ _ := rfl
  replay_empty _ _ := rfl

def ensureInit : StateT Unit ProbComp Bool := pure true

noncomputable def serverEd : AdapterServerConstructorJoint.EdContract generator view setup.joint
    (AdapterServerConstructorStartup.edCore ensureInit) where
  joint rng := (fun seed => (some seed, rng)) <$> PqxdhJointIdentity.sampleSeed
  nativeMarginal _ := by
    simp only [Functor.map_map, AdapterServerConstructorStartup.edCore, ensureInit,
      StateT.run_pure, pure_bind, ite_true]
  realize := signingPair
  privateView _ := rfl
  publicView _ := rfl
  failure := ()
  operation _ := by simp only [Functor.map_map]; rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup.objects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup.objects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup.serverEd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup.serverEd
