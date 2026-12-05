-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformBeaconPublication
/-! Changing only the representation of the successfully written Init bytes commutes with the complete actual publication controller. Original native requests, pending control, signature loops, and all rejection/failure/divergence paths remain identical. This supplies byte-representation compatibility for the concrete source writer, not a successful-publication assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformBeaconEncodingMap
open RegistrationNativePlatformBeaconPublication
open RegistrationBeaconInitExecutor (Spec Result edRank ed_rank)
variable {A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

def option (change : A → B) : core.option.Option A → core.option.Option B
  | .None => .None
  | .Some bytes => .Some (change bytes)

def reply (change : A → B) : RustM (core.option.Option A) → RustM (core.option.Option B)
  | .ok value => .ok (option change value)
  | .fail error => .fail error
  | .div => .div

def result (change : A → B) : RustM (Result A) → RustM (Result B)
  | .ok (.Ok published) => .ok (.Ok ⟨published.pending, change published.encoded⟩)
  | .ok (.Err previous) => .ok (.Err previous)
  | .fail error => .fail error
  | .div => .div

/-- Every original Rust stop remains the same stop under an encoding representation change. -/
theorem continueWith_map {Input : Type} (change : A → B) (action : RustM Input)
    (next : Input → m (RustM (Result A))) :
    result change <$> continueWith action next =
      continueWith action (fun value => result change <$> next value) := by
  cases action <;> first | rfl | simp only [continueWith, map_pure]; rfl

/-- Source publication preserves the literal pending object while mapping only successful encoded bytes. -/
theorem ready (change : A → B) (encode : registration.InitView → m (RustM (core.option.Option A)))
    (pending : registration.BeaconInitReady) :
    result change <$> RegistrationNativePlatformBeaconPublication.ready encode pending =
      RegistrationNativePlatformBeaconPublication.ready (fun view => reply change <$> encode view) pending := by
  unfold RegistrationNativePlatformBeaconPublication.ready
  rw [continueWith_map]
  apply congrArg (continueWith pending.message)
  funext view
  rw [map_bind, bind_map_left]
  apply bind_congr
  intro encoded
  cases encoded with
  | fail error | div => simp only [map_pure]; rfl
  | ok value => cases value <;> simp only [map_pure] <;> rfl

theorem hash (change : A → B) (impl : QueryImpl Spec m)
    (encode : registration.InitView → m (RustM (core.option.Option A))) (pending : registration.BeaconInitHash) :
    result change <$> fromHash impl encode pending =
      fromHash impl (fun view => reply change <$> encode view) pending := by
  unfold fromHash
  rw [continueWith_map]
  apply congrArg (continueWith pending.request)
  funext request
  rw [map_bind]
  apply bind_congr
  intro digest
  rw [continueWith_map]
  apply congrArg (continueWith (pending.resume (.Some (RegistrationAuthenticationShared.digestArray digest))))
  funext effect
  cases effect <;> first | exact ready change encode _ | simp only [map_pure]; rfl

theorem ed (change : A → B) (impl : QueryImpl Spec m)
    (encode : registration.InitView → m (RustM (core.option.Option A))) (pending : registration.BeaconEd25519Signing) :
    result change <$> fromEd impl encode pending =
      fromEd impl (fun view => reply change <$> encode view) pending := by
  rw [fromEd.eq_def, fromEd.eq_def, continueWith_map]
  apply congrArg (continueWith pending.request)
  funext request
  rw [map_bind]
  apply bind_congr
  intro actual
  cases resumed : pending.resume actual with
  | fail error | div => simp only [map_pure]; rfl
  | ok effect =>
    cases effect with
    | Ed25519SigningRequested next => exact ed change impl encode next
    | HashRequested next => exact hash change impl encode next
    | _ => simp only [map_pure]; rfl
termination_by edRank pending
decreasing_by exact ed_rank pending actual next resumed

theorem begin (change : A → B) (impl : QueryImpl Spec m)
    (encode : registration.InitView → m (RustM (core.option.Option A)))
    (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins)
    (pin : session.ServerAuthenticationPin) :
    result change <$> RegistrationNativePlatformBeaconPublication.begin impl encode control inputs coins pin =
      RegistrationNativePlatformBeaconPublication.begin impl (fun view => reply change <$> encode view) control inputs coins pin := by
  unfold RegistrationNativePlatformBeaconPublication.begin
  rw [continueWith_map]
  apply congrArg (continueWith (registration.begin_beacon_init control inputs coins pin))
  funext effect
  cases effect <;> first | exact ed change impl encode _ | simp only [map_pure]; rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformBeaconEncodingMap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformBeaconEncodingMap.continueWith_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformBeaconEncodingMap.continueWith_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformBeaconEncodingMap.ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformBeaconEncodingMap.ready

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformBeaconEncodingMap.hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformBeaconEncodingMap.hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformBeaconEncodingMap.ed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformBeaconEncodingMap.ed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformBeaconEncodingMap.begin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformBeaconEncodingMap.begin
