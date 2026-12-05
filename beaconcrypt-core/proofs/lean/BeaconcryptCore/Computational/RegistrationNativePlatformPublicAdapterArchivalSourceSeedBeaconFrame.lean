-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformExperiment
/-! Actual native Beacon execution preserves the auxiliary seed table and the complete role-use map whenever its internally audited callbacks contain no hidden installation. All original native, World, KEM and caller-platform effects remain present. The later concrete source corollaries discharge the callback audit from actual controller bodies. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame
open PqxdhServerAuthExperiment (Setup Checks Codec)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet (Hidden Quiet)
variable {n : Nat} {I KemSK Reader Response Value Platform : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

def fields (before : PqxdhRecordLiftWorld.State n) := (before.seeds, before.used)
def nativeFields (before : RegistrationNativeExperiment.State n KemSK source) := fields before.server.world.world.1

/-- The original counted uniform sampler updates its genuine counters without touching seed bookkeeping. -/
theorem sampled (work : ProbComp Value) (before : PqxdhRecordLiftWorld.State n)
    (outcome : Value × PqxdhRecordLiftWorld.State n)
    (supported : outcome ∈ support ((PqxdhRecordLiftWorld.sampled work).run before)) : fields outcome.2 = fields before := by
  simp only [PqxdhRecordLiftWorld.sampled, StateT.run, bind_pure_comp, support_map] at supported
  obtain ⟨result, _drawn, same⟩ := supported
  cases same
  rfl

/-- Every actual allowed World effect, including known-kernel installation and refusal, retains both fields. -/
theorem effects (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (allowed : match query with | .inr capability => ¬RegistrationNativeSeedDelayFrames.ReadsSeed capability | _ => True)
    (before : PqxdhRecordLiftWorld.State n) (outcome : (PqxdhRecordLiftInterface.EnvEffects n).Range query × PqxdhRecordLiftWorld.State n)
    (supported : outcome ∈ support ((PqxdhRecordLiftWorld.effects query).run before)) : fields outcome.2 = fields before := by
  have quiet : RegistrationNativeG3KnownWorldFrameCore.Allowed (.inr (.inl query)) := by
    cases query <;> exact allowed
  have kept := RegistrationNativeG3AuditWorldFrame.keeps setup codec route (.inr (.inl query)) quiet before outcome supported
  exact Prod.ext kept.1 kept.2

/-- The full genuine native primitive/KEM provider frames both fields; it is not replaced with an abstract successful reply. -/
theorem trusted (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain) (allowed : ¬Hidden query)
    (before : RegistrationNativeExperiment.State n KemSK source)
    (outcome : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query × RegistrationNativeExperiment.State n KemSK source)
    (supported : outcome ∈ support ((RegistrationNativeExperiment.trusted setup checks representation created source query).run before)) :
    nativeFields outcome.2 = nativeFields before := by
  cases query with
  | inl effect =>
    simp only [RegistrationNativeExperiment.trusted, RegistrationNativeExperiment.world, RegistrationNativeExperiment.server,
      StateT.run, Functor.map_map, support_map] at supported
    obtain ⟨result, stepped, same⟩ := supported
    cases same
    exact effects setup codec route effect (by cases effect with | inl coin => trivial | inr capability => exact allowed) before.server.world.world.1 result stepped
  | inr query =>
    simp only [RegistrationNativeExperiment.trusted, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨result, stepped, same⟩ := supported
    cases same
    exact sampled _ before.server.world.world.1 result stepped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.sampled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.sampled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.effects
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.trusted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.trusted
