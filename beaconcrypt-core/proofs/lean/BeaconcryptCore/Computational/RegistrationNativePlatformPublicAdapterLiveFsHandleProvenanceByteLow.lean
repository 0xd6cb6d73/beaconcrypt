-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceSourceLaws
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-! The low observer has the exact complete tagged byte marginal by applying deterministic decoration to the original full Word comparison. Coordinates come from the same reached receipt trace, with the original token update and pin cache. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem lowO_lift (root : RootOutput) (parsed : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : WordStateO n source P KemSK)
    (prior : InvW cfg.setup.hmac before.1) :
    Prod.map id (projectWordO cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordO cfg index target)
        (tauG (realizeRootO cfg.setup.source root) (realizeObsO cfg.setup.source root) (.low parsed query))).run before) =
      (taggedWordB cfg index target root (.low parsed query)).run (projectWordO cfg.setup.source root before) := by
  let decorate := fun result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × Obs) × StateB n source P KemSK =>
    let reported := RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report
      (projW cfg.setup.source root before.1).1.2.2 result.2.1.2.2
    ((result.1.1, (result.1.2, reported)), ((result.2.1,
      RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tokenUpdate
        (n := n) (source := source) (KemSK := KemSK) (.inl (.inl (parsed, query))) result.1 reported before.2), result.2.2))
  calc
    _ = decorate <$> (Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
        ((simulateQ (wordH cfg index target)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.tau (interp cfg root) (.low parsed query))).run before.1)) := by
      simp only [tauG, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.tau,
        simulateQ_map, simulateQ_spec_query, StateT.run_map]
      simp only [wordO, StateT.run, simulateQ_map, Functor.map_map]
      congr 1
      funext result
      simp only [decorate, Prod.map_apply, id_eq, projectWordO, projW, renderWord,
        report_render, realizeObsO, interp]
      rw [tokenUpdate_render (n := n) (source := source) (KemSK := KemSK) cfg.setup.source root parsed query result.1.1 _ _ _]
    _ = decorate <$> (wordB cfg index target root (.low parsed query)).run (projW cfg.setup.source root before.1) :=
      congrArg (fun work => decorate <$> work) (actual_word_lift cfg index target root (.low parsed query) before.1 prior)
    _ = _ := by
      simp only [wordB, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lower, simulateQ_spec_query]
      convert (tagged_low_run cfg index target root parsed query (projW cfg.setup.source root before.1) before.2).symm using 1 <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lowO_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.lowO_lift
