-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeCreateCosts
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The current native Beacon constructor uses only its actual identity and prekey randomness before indexed KEM birth. The removed Beacon ML credential and fingerprint hash incur no fabricated source fee. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate
open PqxdhRecordLiftInterface (EffectKind)
open RegistrationNativePrimitiveCosts (coinCost)
open RegistrationNativeCreateCosts (preparedBill administrativeCost)
open RegistrationNativeTrustedCosts (bill)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_bind)
variable {n : Nat} {I KemSK Auxiliary : Type} {base : OracleSpec I}
/-- Actual constructor source bill:64 classical bytes, one KEM birth and one owner allocation. -/
def createBill (qKem : Nat) (kind : EffectKind) : Nat := preparedBill kind + (coinCost qKem kind + administrativeCost kind)
/-- Every current native constructor path has the exact preflight source bill, without a Beacon ML-generation premise. -/
theorem create_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (qKem : Nat) (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (kind : EffectKind) :
    Weighted (bill (n := n) qKem kind) (((RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId).run owners).run env)
      (createBill qKem kind) := by
  simp only [RegistrationNativeBeaconFrontend.create, StateT.run_bind, createBill]
  apply weighted_bind _ _ _ _ _ (RegistrationNativeCreateCosts.prepare_exact_bound source qKem edPin mlPin keyId owners env kind)
  rintro ⟨⟨prepared, current⟩, environment⟩
  cases prepared with
  | fail error | div => trivial
  | ok optional =>
    cases optional with
    | none => trivial
    | some prepared => exact RegistrationNativeCreateCosts.append_bound setup source qKem edPin keyId prepared.pin prepared.identity prepared.prekey current environment kind
/-- The actual native public constructor retains that precise bill through owner restoration and trusted source embedding. -/
theorem frontend_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (qSign qKem : Nat) (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : RegistrationNativePublicFrontend.State source) (kind : EffectKind) :
    Weighted (fun query => RegistrationNativeRestrictedCosts.bill qSign qKem query kind)
      ((RegistrationNativePublicFrontend.handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey
        (.inr (.create edPin mlPin keyId))).run before) (createBill qKem kind) := by
  have actual := RegistrationNativeTrustedCosts.embedded_program qSign qKem kind _ _
    (create_bound (n := n) setup source qKem edPin mlPin keyId
      (before.beacons.map RegistrationNativePublicOwners.restore) before.environment kind)
  simpa only [RegistrationNativePublicFrontend.handler, RegistrationNativePublicFrontend.beacon,
    RegistrationNativePublicOwners.create, RegistrationNativePublicOwners.executeLocal, StateT.run,
    simulateQ_map, Weighted, isQueryBound_map_iff] using actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.createBill' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.createBill

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.create_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.create_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.frontend_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.frontend_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.create_bound includes [
  BeaconcryptCore.Computational.RegistrationNativeCreateCosts.prepare_exact_bound,
  BeaconcryptCore.Computational.RegistrationNativeCreateCosts.append_bound]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.frontend_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCreate.create_bound,
  BeaconcryptCore.Computational.RegistrationNativeTrustedCosts.embedded_program]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.create includes [
  BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.prepare,
  BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend.appendBorn]
