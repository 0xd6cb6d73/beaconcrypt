-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceJointLow
/-! Every actual observer query appends to the permanent source receipt trace. This source fact lifts through arbitrary Word-interface programs and transports earlier client roots and snapshot origins across read callbacks without a caller frame or log-growth premise. -/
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

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem wordO_source_grow (query : (VSpec RootO ObsO source KemSK).Domain)
    (before : WordStateO n source P KemSK) (prior : WordInvO cfg.setup.hmac index before)
    (result : (VSpec RootO ObsO source KemSK).Range query × WordStateO n source P KemSK)
    (supported : result ∈ support ((wordO cfg index target query).run before)) :
    ∃ suffix, result.2.1.1.2.2 = before.1.1.2.2 ++ suffix := by
  cases query with
  | low parsed query =>
      simp only [wordO, StateT.run, support_map] at supported
      obtain ⟨reached, actual, rfl⟩ := supported
      obtain ⟨suffix, reads, _observed⟩ := (low_facts cfg index parsed query before.1 before.2 reached
        prior.original prior.chronology prior.tokens actual).1.appended
      exact ⟨suffix, reads⟩
  | view =>
      simp only [wordO, StateT.run, support_map] at supported
      obtain ⟨reached, actual, rfl⟩ := supported
      exact ⟨[], by simpa only [List.append_nil] using (source_view_frame before.1 reached actual).reads⟩
  | read transcript request =>
      simp only [wordO, StateT.run, support_map] at supported
      obtain ⟨reached, actual, rfl⟩ := supported
      exact ⟨[], by simpa only [List.append_nil] using
        (source_read_frame cfg.created cfg.credential target transcript request before.1 reached actual).reads⟩
  | kem handle =>
      simp only [wordO, StateT.run, support_map] at supported
      obtain ⟨reached, actual, rfl⟩ := supported
      exact ⟨[], by simpa only [List.append_nil] using
        (source_kem_frame cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle before.1 reached actual).reads⟩

theorem wordO_program_grow {Value : Type} (work : OracleComp (VSpec RootO ObsO source KemSK) Value)
    (before : WordStateO n source P KemSK) (prior : WordInvO cfg.setup.hmac index before)
    (result : Value × WordStateO n source P KemSK)
    (supported : result ∈ support ((simulateQ (wordO cfg index target) work).run before)) :
    ∃ suffix, result.2.1.1.2.2 = before.1.1.2.2 ++ suffix := by
  have kept := OracleComp.simulateQ_run_preserves_inv_of_query (wordO cfg index target)
    (fun state : WordStateO n source P KemSK => WordInvO cfg.setup.hmac index state ∧
      ∃ suffix, state.1.1.2.2 = before.1.1.2.2 ++ suffix)
    (by
      rintro query state ⟨held, past, earlier⟩ reached actual
      have post := wordO_source_inv cfg index target query state held reached actual
      obtain ⟨more, later⟩ := wordO_source_grow cfg index target query state held reached actual
      exact ⟨post, past ++ more, by rw [later, earlier, List.append_assoc]⟩)
    work before ⟨prior, [], by simp⟩ result supported
  exact kept.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO_source_grow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO_source_grow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO_program_grow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO_program_grow
