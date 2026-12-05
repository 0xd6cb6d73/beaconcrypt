-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness
/-! The exact disclosure candidate list keeps all six aligned blocks of every root-input reply and every repeated observation. Its length is bounded without byte distinctness or any source invariant. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
open RegistrationNativePlatformPublicAdapterLiveDisclosure
open RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

theorem values_bound (observations : List (Nat × Request × Option (Secret source KemSK))) :
    (observations.flatMap (fun entry => recordValues entry.2.2)).length ≤ 6 * observations.length := by
  induction observations with
  | nil => simp
  | cons entry past ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have componentBound := recordValues_bound entry.2.2
    omega
/-- The original known list is bounded by its actual observation count, including an arbitrary initial prefix. -/
theorem known_length (prior : List RatchetChain) (history : History source KemSK) :
    (known prior history).length ≤ prior.length + 6 * history.observations.length := by
  simpa only [known, List.length_append] using Nat.add_le_add_left (values_bound history.observations) prior.length

/-- The exact history-only candidate list needs no additional derivation allowance. -/
noncomputable def qCand (_budget : PqxdhDeploymentInterface.Budget) (qRead : Nat) : Nat := 6 * qRead

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.values_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.values_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.known_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.known_length
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand
