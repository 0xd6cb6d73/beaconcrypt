-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceTokenPreserve
/-! The actual low-query syntax selects the already proved root, birth, ordinary and frame callbacks. Their unified source facts preserve chronology, ordered reports and deterministic token metadata without a caller whole-method contract. -/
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

open PqxdhCorrelatedExtractFamily (Message)

theorem tokenUpdateH_passthrough (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (reported : ReportH)
    (tags : Nat → Option Message)
    (belongs : queryClass (.low parsed query) = .ordinary ∨ queryClass (.low parsed query) = .frames) :
    tokenUpdateH query reply reported tags = tags := by
  rcases query with ((coin | command) | refused)
  · rfl
  · cases command <;> try rfl
    rcases belongs with ordinary | frames
    · cases ordinary
    · cases frames
  · rfl

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)

theorem low_facts (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : StateH n source P KemSK) (tags : Nat → Option Message)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option Handle)) × StateH n source P KemSK)
    (priorInv : InvW cfg.setup.hmac before) (priorChronology : CacheChronology index before)
    (priorOrigins : TokenOrigins before tags) (supported : result ∈ support ((lowH cfg index parsed query).run before)) :
    ReceiptProgress index ([], before) (result.1.2, result.2) ∧
      TokenOrigins result.2 (tokenUpdateH query result.1.1 (reportH before.1.2.2 result.2.1.2.2) tags) := by
  by_cases ordinary : queryClass (.low parsed query) = .ordinary
  · have actual := low_ordinary_fields cfg index parsed query ordinary before result supported
    refine ⟨actual.1, ?_⟩
    rw [tokenUpdateH_passthrough parsed query result.1.1 _ tags (Or.inl ordinary)]
    exact low_ordinary_origins cfg index parsed query ordinary before tags result priorOrigins supported
  · by_cases frames : queryClass (.low parsed query) = .frames
    · have actual := low_frame_fields cfg index parsed query frames before result supported
      refine ⟨actual.1, ?_⟩
      rw [tokenUpdateH_passthrough parsed query result.1.1 _ tags (Or.inr frames)]
      exact low_frame_origins cfg index parsed query frames before tags result priorOrigins supported
    · rcases query with ((coin | command) | refused)
      · exact False.elim (frames rfl)
      · cases command <;> try exact False.elim (ordinary rfl)
        case accept raw =>
          exact ⟨low_accept_progress cfg index parsed raw before result supported,
            low_accept_origins cfg index parsed raw before tags result priorInv priorChronology priorOrigins supported⟩
        case build token payload =>
          exact ⟨(low_build_fields cfg index parsed token payload before result supported).1,
            low_build_origins cfg index parsed token payload before tags result priorOrigins supported⟩
        case finish publicIndex raw =>
          exact ⟨(low_finish_fields cfg index publicIndex parsed raw before result supported).1,
            low_finish_origins cfg index parsed publicIndex raw before tags result priorOrigins supported⟩
        all_goals exact False.elim (frames rfl)
      · exact False.elim (ordinary rfl)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenUpdateH_passthrough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenUpdateH_passthrough

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_facts
