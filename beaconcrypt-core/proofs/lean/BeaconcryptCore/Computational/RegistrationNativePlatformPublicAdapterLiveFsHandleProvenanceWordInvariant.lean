-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceByteOther
/-! The source observer invariant strengthens the original Word invariant with exact cache chronology and live token coordinates. It is preserved by the actual one-run observer at every source outcome, including failed Accept, consumed Build and failed Finish. -/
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

structure WordInvO (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (state : WordStateO n source P KemSK) : Prop where
  original : InvW hmac state.1
  chronology : CacheChronology index state.1
  tokens : TokenOrigins state.1 state.2

theorem wordInvO_frame (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (before after : StateH n source P KemSK) (tags : TagsO) (prior : WordInvO hmac index (before, tags))
    (actual : ReferenceFrame before after) : WordInvO hmac index (after, tags) := by
  refine ⟨referenceFrame_inv hmac before after prior.original actual, ?_, tokenOrigins_frame before after tags prior.tokens actual⟩
  simpa only [CacheChronology, actual.reads, actual.cache] using prior.chronology

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem wordO_source_inv (query : (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec RootO ObsO source KemSK).Domain)
    (before : WordStateO n source P KemSK) (prior : WordInvO cfg.setup.hmac index before)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec RootO ObsO source KemSK).Range query × WordStateO n source P KemSK)
    (supported : result ∈ support ((wordO cfg index target query).run before)) :
    WordInvO cfg.setup.hmac index result.2 := by
  cases query with
  | low parsed query =>
      simp only [wordO, StateT.run, support_map] at supported
      obtain ⟨reached, actual, rfl⟩ := supported
      have fields := low_facts cfg index parsed query before.1 before.2 reached prior.original prior.chronology prior.tokens actual
      exact ⟨source_low_inv cfg index parsed query before.1 reached prior.original actual,
        fields.1.chronology prior.chronology, fields.2⟩
  | view =>
      simp only [wordO, StateT.run, support_map] at supported
      obtain ⟨reached, actual, rfl⟩ := supported
      exact wordInvO_frame cfg.setup.hmac index before.1 reached.2 before.2 prior (source_view_frame before.1 reached actual)
  | read transcript request =>
      simp only [wordO, StateT.run, support_map] at supported
      obtain ⟨reached, actual, rfl⟩ := supported
      exact wordInvO_frame cfg.setup.hmac index before.1 reached.2 before.2 prior
        (source_read_frame cfg.created cfg.credential target transcript request before.1 reached actual)
  | kem handle =>
      simp only [wordO, StateT.run, support_map] at supported
      obtain ⟨reached, actual, rfl⟩ := supported
      exact wordInvO_frame cfg.setup.hmac index before.1 reached.2 before.2 prior
        (source_kem_frame cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle before.1 reached actual)

theorem wordO_program_inv {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec RootO ObsO source KemSK) Value)
    (before : WordStateO n source P KemSK) (prior : WordInvO cfg.setup.hmac index before)
    (result : Value × WordStateO n source P KemSK)
    (supported : result ∈ support ((simulateQ (wordO cfg index target) work).run before)) :
    WordInvO cfg.setup.hmac index result.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (wordO cfg index target)
    (WordInvO cfg.setup.hmac index) (fun query state held reached actual =>
      wordO_source_inv cfg index target query state held reached actual) work before prior result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.WordInvO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.WordInvO
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordInvO_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordInvO_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO_source_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO_source_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO_program_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO_program_inv
