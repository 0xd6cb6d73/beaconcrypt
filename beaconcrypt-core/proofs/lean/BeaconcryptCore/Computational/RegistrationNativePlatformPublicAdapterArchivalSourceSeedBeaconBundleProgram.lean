-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundlePublication
/-! The complete actual dynamic Bundle source program contains no hidden installation, for arbitrary allocator and serializer replies. This closed syntactic certificate includes original one-time sampling, the actual Ed/hash stages and owner phase effects; no writer-success premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleProgram
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I E KemSK Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "M" => RegistrationNativePlatformGenericBundle.M source Auxiliary
  (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK))
attribute [local irreducible] PqxdhJointGapDh.sampleScalar RegistrationNativePlatformBeaconPublication.begin

/-- Every actual dynamic Bundle source branch emits only allowed trusted effects, independent of writer replies. -/
theorem program (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) :
    Quiet (n := n) (Auxiliary := Auxiliary) (RegistrationNativePlatformGenericBundle.program E setup source index) := by
  unfold RegistrationNativePlatformGenericBundle.program RegistrationNativePlatformGenericBundle.bundle
  apply bind_quiet _ _ get_quiet
  intro owners
  cases owners[index]? with
  | none => exact pure_quiet _
  | some owner =>
    dsimp only
    cases owner.phase <;> dsimp only
    all_goals first
      | exact pure_quiet _
      | apply bind_quiet _ _ (legacy_quiet _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.sample_quiet _))
      | apply bind_quiet _ _ (pure_quiet _)
    all_goals intro oneTime
    all_goals
      apply bind_quiet _ _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundlePublication.begin _
        (fun query => legacy_quiet _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.outgoing_quiet setup index owner query))
        _ (fun view => encoder_quiet view) _ _ _ _)
      intro published
      cases published with
      | fail error | div => exact pure_quiet _
      | ok result => cases result with
        | Err previous => exact pure_quiet _
        | Ok finished =>
          apply bind_quiet _ _ (legacy_quiet _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.modify_quiet _))
          intro changed
          exact bind_quiet _ _ (legacy_quiet _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.effect_quiet _
            (by simp [RegistrationNativeSeedDelayFrames.ReadsSeed]))) (fun _ => pure_quiet _)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleProgram.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleProgram.program
