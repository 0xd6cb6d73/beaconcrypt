-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeKemBeaconFootprint
/-! The actual corrected copy-before-install Finish has zero private indexed KEM creation/reveal cost. Its generic controller allowance is discharged using the real assigned-ID installation; no resource witness is supplied by a security caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBeaconCaps
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativeBeaconFrontend (M Owner)
open RegistrationNativeKemBeaconFootprint (Kind Bounded counted)
variable {n : Nat} {I KemSK Auxiliary Value Next : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private theorem pure_zero (kind : Kind) (value : Value) :
    Bounded (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) kind 0 (pure value) := by
  intro owners environment
  simp only [StateT.run_pure, isQueryBoundP_pure]

private theorem bind_zero (kind : Kind) (work : M n KemSK source Auxiliary Value)
    (next : Value → M n KemSK source Auxiliary Next)
    (first : Bounded kind 0 work) (following : ∀ value, Bounded kind 0 (next value)) :
    Bounded kind 0 (work >>= next) := by
  intro owners environment
  change (((work.run owners).run environment) >>= fun reached =>
    (((next reached.1.1).run reached.1.2).run reached.2)).IsQueryBoundP (counted kind) 0
  exact isQueryBoundP_bind (first owners environment)
    (fun reached _ => following reached.1.1 reached.1.2 reached.2)

private theorem modify_zero (kind : Kind)
    (change : RegistrationNativeBeaconFrontend.State source → RegistrationNativeBeaconFrontend.State source) :
    Bounded (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) kind 0 (modify change) := by
  intro owners environment
  simp only [StateT.run_modify, StateT.run_pure, isQueryBoundP_pure]

private theorem abort_zero (kind : Kind) (owner : Owner source) :
    Bounded (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) kind 0 (RegistrationNativeBeaconFrontend.abort owner) := by
  unfold RegistrationNativeBeaconFrontend.abort
  exact bind_zero kind _ _ (RegistrationNativeKemBeaconFootprint.effect_zero kind _) (fun _ => pure_zero kind _)

/-- The actual assigned-ID installation, including copy and install refusal, creates and reveals no private indexed KEM row. -/
theorem install_zero (kind : Kind) (index : Nat) (owner : Owner source) (completed : registration.CompletedBeacon) :
    Bounded (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) kind 0
      (RegistrationNativePlatformBeaconFinish.install index owner completed) := by
  rw [RegistrationNativePlatformBeaconFinish.install_exact]
  apply bind_zero kind _ _ (RegistrationNativeKemBeaconFootprint.effect_zero kind _)
  intro installed
  cases installed with
  | false => exact bind_zero kind _ _ (abort_zero kind owner) (fun _ => pure_zero kind _)
  | true =>
      exact bind_zero kind _ _ (modify_zero kind _) (fun _ => pure_zero kind _)

/-- The complete current Finish controller has zero indexed creation/reveal cost with its actual installation and all failures retained. -/
theorem finish_zero (setup : Setup base KemSK) (kind : Kind) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    Bounded (n := n) (source := source) (Auxiliary := Auxiliary) kind 0
      (RegistrationNativePlatformBeaconFinish.finish setup source wire index packet) :=
  RegistrationNativeKemBeaconFootprint.finishWith_zero setup kind wire _ (install_zero kind) index packet

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBeaconCaps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBeaconCaps.install_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBeaconCaps.install_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBeaconCaps.finish_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemBeaconCaps.finish_zero
