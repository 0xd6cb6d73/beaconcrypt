-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordQueries
import BeaconcryptCore.Computational.RegistrationAgreementKemBounds
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Actual Server agreement encapsulation counts transport through the candidate-free Word source. The fixed realization witness is proof-only and imposes no key or output identity condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Spec realize observe outcome)

/-- The actual agreement encapsulation stage, before private word realization. -/
def counted (query : Spec.Domain) : Prop := RegistrationAgreementKemBounds.counted .encapsulate query.1
instance countedDecidable (query : Spec.Domain) : Decidable (counted query) :=
  inferInstanceAs (Decidable (RegistrationAgreementKemBounds.counted .encapsulate query.1))

/-- Word realization preserves the source encapsulation call's exact zero/one allowance. -/
theorem realize_bound (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (query : RegistrationAgreementExecutor.Spec.Domain) (marker : RegistrationNativeSecretWord.Word) :
    ((realize candidate query).run marker).IsQueryBoundP counted
      (if RegistrationAgreementKemBounds.counted .encapsulate query then 1 else 0) := by
  cases query <;> simp [realize, StateT.run, isQueryBoundP_map_iff, isQueryBoundP_query_iff,
    counted, RegistrationAgreementKemBounds.counted]

/-- Arbitrary adaptive source agreement programs retain their encapsulation cap through the full marker state. -/
theorem program_bound {Value : Type} (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (work : OracleComp RegistrationAgreementExecutor.Spec Value) (cap : Nat)
    (marker : RegistrationNativeSecretWord.Word)
    (bounded : work.IsQueryBoundP (RegistrationAgreementKemBounds.counted .encapsulate) cap) :
    ((simulateQ (realize candidate) work).run marker).IsQueryBoundP counted cap := by
  exact bounded.simulateQ_run_of_step
    (fun query selected state => by simpa only [selected, ite_true] using realize_bound candidate query state)
    (fun query unselected state => by simpa only [unselected, ite_false] using realize_bound candidate query state) marker

private theorem bound_of_eq {A B C : Type} (left : OracleComp Spec A) (right : OracleComp Spec B)
    (first : A → C) (second : B → C) (same : first <$> left = second <$> right) (cap : Nat)
    (bounded : left.IsQueryBoundP counted cap) : right.IsQueryBoundP counted cap :=
  (isQueryBoundP_map_iff right second cap).1 ((isQueryBoundP_iff_of_map_eq (p := counted) same).1 bounded)

/-- The actual candidate-free Server agreement issues at most one encapsulation request on every reply path. -/
theorem server_bound (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated).IsQueryBoundP counted 1 := by
  let candidate : PqxdhKemIndCca.MlKemSharedSecret := List.Vector.replicate 32 0
  exact bound_of_eq _ _ observe (outcome candidate)
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server_realize candidate control status authenticated) 1
    (program_bound candidate
      (RegistrationAgreementExecutor.server control status authenticated) 1
      RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial
      (RegistrationAgreementKemBounds.server .encapsulate control status authenticated))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.counted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.counted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.countedDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.countedDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.realize_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.realize_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.program_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.server_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.server_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.server_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry.server_realize,
  BeaconcryptCore.Computational.RegistrationAgreementKemBounds.server,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.program_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.program_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.realize_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize]
