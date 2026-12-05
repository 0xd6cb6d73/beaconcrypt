-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet
/-! Effectful Init publication remains outside hidden seed installation whenever its literal source callbacks and writer are quiet. The actual application discharges both from the concrete source dictionaries, including all Rust and optional writer failures. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundlePublication
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet
open RegistrationNativePlatformBeaconPublication
open RegistrationBeaconInitExecutor (Spec Result edRank ed_rank)
variable {n : Nat} {E KemSK Auxiliary Encoded Input : Type} {source : RegistrationNativeMldsa.Source}
local notation "M" => RegistrationNativePlatformGenericBundle.M source Auxiliary
  (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK))

attribute [local irreducible] registration.BeaconInitHash.resume registration.BeaconEd25519Signing.resume

private theorem continue_quiet (action : RustM Input) (next : Input → M (RustM (Result Encoded)))
    (quiet : ∀ input, Quiet (next input)) : Quiet (continueWith action next) := by
  cases action <;> first | exact quiet _ | exact pure_quiet _

theorem ready (encode : registration.InitView → M (RustM (core.option.Option Encoded)))
    (quiet : ∀ view, Quiet (encode view)) (pending : registration.BeaconInitReady) :
    Quiet (RegistrationNativePlatformBeaconPublication.ready encode pending) := by
  unfold RegistrationNativePlatformBeaconPublication.ready
  apply continue_quiet
  intro view
  exact bind_quiet _ _ (quiet view) (fun _ => pure_quiet _)

theorem hash (impl : QueryImpl Spec M) (calls : ∀ query, Quiet (impl query))
    (encode : registration.InitView → M (RustM (core.option.Option Encoded)))
    (quiet : ∀ view, Quiet (encode view)) (pending : registration.BeaconInitHash) : Quiet (fromHash impl encode pending) := by
  unfold fromHash
  apply continue_quiet
  intro request
  apply bind_quiet _ _ (calls _)
  intro digest
  apply continue_quiet
  intro effect
  cases effect <;> first | exact ready encode quiet _ | exact pure_quiet _

theorem ed (impl : QueryImpl Spec M) (calls : ∀ query, Quiet (impl query))
    (encode : registration.InitView → M (RustM (core.option.Option Encoded)))
    (quiet : ∀ view, Quiet (encode view)) (pending : registration.BeaconEd25519Signing) : Quiet (fromEd impl encode pending) := by
  rw [fromEd.eq_def]
  apply continue_quiet
  intro request
  apply bind_quiet _ _ (calls _)
  intro actual
  cases resumed : pending.resume actual with
  | fail error | div => exact pure_quiet _
  | ok effect =>
    cases effect with
    | Ed25519SigningRequested next => exact ed impl calls encode quiet next
    | HashRequested next => exact hash impl calls encode quiet next
    | _ => exact pure_quiet _
termination_by edRank pending
decreasing_by exact ed_rank pending actual next resumed

theorem begin (impl : QueryImpl Spec M) (calls : ∀ query, Quiet (impl query))
    (encode : registration.InitView → M (RustM (core.option.Option Encoded)))
    (quiet : ∀ view, Quiet (encode view)) (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs)
    (coins : pqxdh.BeaconCoins) (pin : session.ServerAuthenticationPin) :
    Quiet (RegistrationNativePlatformBeaconPublication.begin impl encode control inputs coins pin) := by
  unfold RegistrationNativePlatformBeaconPublication.begin
  apply continue_quiet
  intro effect
  cases effect <;> first | exact ed impl calls encode quiet _ | exact pure_quiet _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundlePublication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundlePublication.ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundlePublication.ready
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundlePublication.hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundlePublication.hash
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundlePublication.ed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundlePublication.ed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundlePublication.begin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundlePublication.begin
