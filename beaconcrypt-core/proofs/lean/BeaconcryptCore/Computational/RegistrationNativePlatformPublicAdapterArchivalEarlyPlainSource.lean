-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeKemEarlyObservedSource
/-! The complete ordinary early-KEM branch has its exact explicit source preparation and online semantics. The final Bool observer is the identity; no native state, callback history or failure branch is discarded. -/
open CoreModels Aeneas OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalEarlyPlainSource
open PqxdhKemIndCca
variable {K I KemSK Auxiliary : Type} {ambient : OracleSpec K} {base : OracleSpec I}
variable (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
variable (other : QueryImpl ambient (StateT Auxiliary ProbComp)) (initial : ProbComp Auxiliary)
variable (work : OracleComp (RegistrationNativeKemInterface.Spec ambient KemSK) Bool) (count : Nat) (selected : Fin (count + 1)) (real : Bool)

/-- Retaining a final identity observer is exactly the original ordinary early-KEM adversary and branch. -/
theorem branch_observed : RegistrationNativeKemEarlyGame.branch baseImpl kem other initial work count selected real =
    RegistrationNativeKemEarlyObservedGame.branch baseImpl kem other initial work (fun _ bit => bit) count selected real := by
  have identityMap : (fun bit : Bool => bit) <$> work = work := id_map work
  simp only [RegistrationNativeKemEarlyGame.branch, RegistrationNativeKemEarlyGame.adversary,
    RegistrationNativeKemEarlyObservedGame.branch, RegistrationNativeKemEarlyObservedGame.adversary, identityMap]

/-- The unchanged complete branch has its explicit chosen/other-key preparation, genuine encapsulation, independent candidate and full online execution. -/
theorem branch_source
    (bounded : work.IsQueryBoundP (RegistrationNativeKemReservation.IsCreate (ambient := ambient) (KemSK := KemSK)) count)
    (noReveal : work.IsQueryBoundP (RegistrationNativeKemPoolSource.IsReveal (ambient := ambient) (KemSK := KemSK)) 0) :
    RegistrationNativeKemEarlyGame.branch baseImpl kem other initial work count selected real =ᵈ
      RegistrationNativeKemEarlyObservedSource.source baseImpl kem other initial work (fun _ bit => bit) count selected real := by
  rw [branch_observed]
  exact RegistrationNativeKemEarlyObservedSource.branch_source baseImpl kem other initial work _ count selected real bounded noReveal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalEarlyPlainSource.branch_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalEarlyPlainSource.branch_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalEarlyPlainSource.branch_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalEarlyPlainSource.branch_source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalEarlyPlainSource
