-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformGenericBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformBeaconEncodingMap
/-! Mapping successful encoded Init bytes preserves the complete native Bundle controller and both owner/environment states. This is representation transport through the actual source controller, including every refusal and Rust stop. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformBundleEncodingMap
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativePlatformGenericBundle
variable {n : Nat} {KemSK Auxiliary A B : Type} {source : RegistrationNativeMldsa.Source}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

def optional (change : A → B) : RustM (Option A) → RustM (Option B)
  | .ok value => .ok (value.map change)
  | .fail error => .fail error
  | .div => .div

theorem bundle_map {ι : Type} {base : OracleSpec ι} (change : A → B)
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (encode : registration.InitView → M source Auxiliary m (RustM (core.option.Option A))) (index : Nat) :
    optional change <$> bundle implementation setup source encode index =
      bundle implementation setup source
        (fun view => RegistrationNativePlatformBeaconEncodingMap.reply change <$> encode view) index := by
  unfold bundle
  rw [map_bind]
  apply bind_congr
  intro owners
  cases owned : owners[index]? with
  | none => simp only [map_pure]; rfl
  | some owner =>
    cases phase : owner.phase <;> simp only [phase, map_pure]
    all_goals try rfl
    all_goals
      rw [map_bind]
      apply bind_congr
      intro oneTime
      rw [map_bind, ← RegistrationNativePlatformBeaconEncodingMap.begin change, bind_map_left]
      apply bind_congr
      intro published
      cases published with
      | fail error | div => simp only [map_pure]; rfl
      | ok value =>
        cases value with
        | Err previous => simp only [map_pure]; rfl
        | Ok finished =>
          simp only [map_bind, map_pure]
          rfl
omit [LawfulMonad m] in
theorem legacy_get (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m) :
    liftLegacy (source := source) (Auxiliary := Auxiliary) implementation
      (get : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary (RegistrationNativeBeaconFrontend.State source)) = get := by
  funext owners environment
  rfl

theorem legacy_hom (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m) :
    Cslib.IsMonadHom (RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary)
      (M source Auxiliary m) (liftLegacy implementation) :=
  .mk' (liftLegacy_pure implementation) (liftLegacy_bind implementation)

/-- The complete ordinary native Bundle commutes with its actual common interpreter, retaining both full state layers. -/
theorem bundle_lift {ι : Type} {base : OracleSpec ι}
    (implementation : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
    (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (encode : registration.InitView → RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary
      (RustM (core.option.Option A))) (index : Nat) :
    liftLegacy implementation (RegistrationNativePlatformBundle.bundle setup source encode index) =
      bundle implementation setup source (fun view => liftLegacy implementation (encode view)) index := by
  unfold RegistrationNativePlatformBundle.bundle bundle
  rw [liftLegacy_bind, legacy_get]
  apply bind_congr
  intro owners
  cases owned : owners[index]? with
  | none => exact liftLegacy_pure implementation _
  | some owner =>
    cases phase : owner.phase <;> simp only [phase, liftLegacy_pure]
    all_goals
      rw [liftLegacy_bind]
      apply bind_congr
      intro oneTime
      rw [liftLegacy_bind, RegistrationNativePlatformBeaconMap.begin (legacy_hom implementation)]
      apply bind_congr
      intro published
      cases published with
      | fail error | div => exact liftLegacy_pure implementation _
      | ok value =>
        cases value with
        | Err previous => exact liftLegacy_pure implementation _
        | Ok finished => simp only [liftLegacy_bind, liftLegacy_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformBundleEncodingMap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformBundleEncodingMap.bundle_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformBundleEncodingMap.bundle_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformBundleEncodingMap.legacy_get' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformBundleEncodingMap.legacy_get

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformBundleEncodingMap.legacy_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformBundleEncodingMap.legacy_hom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformBundleEncodingMap.bundle_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformBundleEncodingMap.bundle_lift
