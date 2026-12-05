-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCompiler
/-! Ordinary IND-CCA interfaces do not reveal a challenge's private sampler cost. These local equations remove only the private uniform ledger from the actual counted KEM leaf while retaining its exact reply, full private pool and every operational World field. Actual resource certificates remain on the original counted execution. -/
open CoreModels Aeneas OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCost

/-- A true native draw receipt changes only the private uniform counter. -/
theorem advance_mask {n : Nat} (before : PqxdhRecordLiftWorld.State n) (draws : Nat) :
    RegistrationNativeKemWorldUniform.mask (RegistrationNativeMldsaCapability.advance .native before draws) =
      RegistrationNativeKemWorldUniform.mask before := rfl

/-- The actual counted KEM leaf projects to the ordinary same-reply indexed primitive without any challenge-cost side channel. -/
theorem call_mask {n : Nat} {I KemSK : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : (RegistrationNativeKemCountedCapability.LeafSpec KemSK).Domain)
    (before : PqxdhRecordLiftWorld.State n) (pool : PqxdhLiveKemBirth.Pool KemSK) :
    (fun result => ((result.1.1, RegistrationNativeKemWorldUniform.mask result.1.2), result.2)) <$>
      RegistrationNativeKemCountedProgram.runState setup.baseImpl setup.kem
        (RegistrationNativeKemCountedProgram.call selected) before pool =
      (fun result => ((result.1, RegistrationNativeKemWorldUniform.mask before), result.2)) <$>
        (RegistrationNativeKemCountedCapability.draw setup.baseImpl setup.kem selected).run pool := by
  rw [RegistrationNativeKemCountedProgram.call_source, Functor.map_map]
  have same := congrArg (fun computation =>
    (fun result => ((result.1.1, result.2), result.1.2)) <$> computation)
    (RegistrationNativeKemWorldUniform.sampled_mask
      ((RegistrationNativeKemCountedCapability.draw setup.baseImpl setup.kem selected).run pool) before)
  simpa only [Functor.map_map, Prod.map, id_eq] using same

/-- Omitting the private uniform analysis counter preserves every disclosed current classical source field. -/
theorem fields_mask {n : Nat} {source : RegistrationNativeMldsa.Source}
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (before : RegistrationNativeKemServerState.State n source) :
    RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created (RegistrationNativeKemServerState.mask before) =
      RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created before := rfl

/-- The same projection retains the actual earlier generated Server scalar, including failed accepts. -/
theorem ephemeral_mask {n : Nat} {source : RegistrationNativeMldsa.Source}
    (before : RegistrationNativeKemServerState.State n source) :
    RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral (RegistrationNativeKemServerState.mask before) =
      RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral before := rfl

/-- The post client's existing shared BLAKE2b cache is never reset by uniform-counter projection. -/
theorem cache_mask {n : Nat} {source : RegistrationNativeMldsa.Source}
    (before : RegistrationNativeKemServerState.State n source) :
    (RegistrationNativeKemServerState.mask before).server.world.world.1.primitive.2 =
      before.server.world.world.1.primitive.2 := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCost.advance_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCost.advance_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCost.call_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCost.call_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCost.fields_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCost.fields_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCost.ephemeral_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCost.ephemeral_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCost.cache_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCost.cache_mask
