-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore
/-! Public KEM keys needed for the FS witness are recoverable from the masked retained owner roster under the maintained source alignment invariant. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessRoster
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The complete ordered public-key family is already in the masked owner roster; no private KEM secret is required. -/
theorem keys_aligned (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (native : RegistrationNativeExperiment.State n KemSK source)
    (aligned : RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.Aligned setup native) :
    native.pool.keys.map Prod.fst = native.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic := by
  apply List.ext_getElem?
  intro index
  simp only [List.getElem?_map]
  cases found : native.beacons[index]? with
  | none =>
    have outside : native.beacons.length ≤ index := by simpa only [List.getElem?_eq_none_iff] using found
    rw [List.getElem?_eq_none (by rw [aligned.1.1]; exact outside)]
    rfl
  | some owner =>
    have handle := aligned.1.2 index owner found
    obtain ⟨pair, pairAt, key⟩ := aligned.2.1.2 owner (List.mem_of_getElem? found)
    rw [handle] at pairAt
    rw [pairAt]
    exact congrArg some key

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessRoster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessRoster.keys_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessRoster.keys_aligned
