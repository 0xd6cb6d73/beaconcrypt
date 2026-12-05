-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceTokenOrigins
/-! Observation preservation follows from the actual lifting and source ASTs. Arbitrary persistent work can change its reached state while the per-call root observation coordinate remains exactly copied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Beacon-local work keeps the actual per-call root observation list. -/
def ObsStable {Value : Type}
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) : Prop :=
  ∀ owners environment before result,
    result ∈ support ((((work.run owners).run environment).run before)) → result.2.1 = before.1

theorem lifted_program_observed {J Value : Type} {spec : OracleSpec J}
    (handler : QueryImpl spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (work : OracleComp spec Value) (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ (fun query => liftObservedH (handler query)) work).run before)) :
    result.2.1 = before.1 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (fun query => liftObservedH (handler query)) (fun state => state.1 = before.1)
    (by
      intro query state same reached first
      simp only [lift_observed_run, support_map] at first
      obtain ⟨actual, _actual, rfl⟩ := first
      exact same)
    work before rfl result supported

theorem frontend_observed_stable {Value : Type}
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work) :
    ObsStable (frontendObservedH (P := P) work quiet) := by
  intro owners environment before result supported
  exact lifted_program_observed _ _ before result supported

theorem base_lift_stable {Value : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) :
    ObsStable (beaconBaseH (liftObservedH work)) := by
  intro owners environment before result supported
  simp only [beacon_base_run, lift_observed_run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _first, rfl⟩ := supported
  rfl

theorem obs_pure {Value : Type} (value : Value) :
    ObsStable (pure value : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) := by
  intro owners environment before result supported
  simp only [StateT.run_pure, mem_support_pure_iff] at supported
  exact supported.symm ▸ rfl

theorem obs_bind {Value Next : Type}
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (next : Value → BM (n := n) (source := source) (P := P) (KemSK := KemSK) Next)
    (firstStable : ObsStable work) (nextStable : ∀ value, ObsStable (next value)) : ObsStable (work >>= next) := by
  intro owners environment before result supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, first, rest⟩ := supported
  exact (nextStable actual.1.1.1 actual.1.1.2 actual.1.2 actual.2 result rest).trans
    (firstStable owners environment before actual first)

theorem obs_map {Value Next : Type} (f : Value → Next)
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (stable : ObsStable work) : ObsStable (f <$> work) := by
  intro owners environment before result supported
  simp only [StateT.run_map, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  exact stable owners environment before actual first

theorem obs_records_program {I Value : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationRecordPrimitives.Spec Value) :
    ObsStable (simulateQ (beaconRecordsH (n := n) (source := source) (P := P) setup wire) work) := by
  induction work using OracleComp.inductionOn with
  | pure value =>
      simp only [simulateQ_pure]
      exact obs_pure value
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      exact obs_bind _ _ (frontend_observed_stable _ _) ih

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ObsStable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ObsStable
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lifted_program_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lifted_program_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.frontend_observed_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.frontend_observed_stable
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.base_lift_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.base_lift_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.obs_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.obs_pure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.obs_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.obs_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.obs_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.obs_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.obs_records_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.obs_records_program
