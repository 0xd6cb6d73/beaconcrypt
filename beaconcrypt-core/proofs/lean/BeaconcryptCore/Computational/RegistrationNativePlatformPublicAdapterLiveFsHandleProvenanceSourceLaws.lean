-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceWrapper
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-! All five actual accepted callback classes are supplied internally to the original complete Word comparison. Original source-support preservation is assembled from concrete low syntax and actual outer frames, without a caller class-law or post-invariant premise. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec tau)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem actual_word_lift (root : RootOutput)
    (query : (VSpec ratchet.RatchetChain Obs source KemSK).Domain) (before : StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordH cfg index target) (tau (interp cfg root) query)).run before) =
      (wordB cfg index target root query).run (projW cfg.setup.source root before) :=
  word_lift cfg index target
    (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.laws cfg index target)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.laws cfg index target)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.laws cfg index target)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleReads.laws cfg index target)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.laws cfg index target)
    root query before prior

theorem source_low_inv (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option Handle)) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before) (supported : result ∈ support ((lowH cfg index parsed query).run before)) :
    InvW cfg.setup.hmac result.2 := by
  by_cases ordinary : queryClass (.low parsed query) = .ordinary
  · exact RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.low_ordinary_inv cfg index parsed query ordinary before result prior supported
  · by_cases frames : queryClass (.low parsed query) = .frames
    · exact RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.low_frame_inv cfg index parsed query frames before result prior supported
    · rcases query with ((coin | command) | refused)
      · exact False.elim (frames rfl)
      · cases command <;> try exact False.elim (ordinary rfl)
        case accept raw =>
          exact RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.low_accept_inv cfg index parsed raw before result prior supported
        case build token payload =>
          exact RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_build_inv cfg index parsed token payload before result prior supported
        case finish publicIndex raw =>
          exact RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_finish_inv cfg index parsed publicIndex raw before result prior supported
        all_goals exact False.elim (frames rfl)
      · exact False.elim (ordinary rfl)

theorem source_word_inv (query : (VSpec Handle (List (Option Handle)) source KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (VSpec Handle (List (Option Handle)) source KemSK).Range query × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before) (supported : result ∈ support ((wordH cfg index target query).run before)) :
    InvW cfg.setup.hmac result.2 := by
  cases query with
  | view => exact referenceFrame_inv cfg.setup.hmac before result.2 prior (source_view_frame before result supported)
  | low parsed query => exact source_low_inv cfg index parsed query before result prior supported
  | read transcript request =>
      exact referenceFrame_inv cfg.setup.hmac before result.2 prior
        (source_read_frame cfg.created cfg.credential target transcript request before result supported)
  | kem handle =>
      exact referenceFrame_inv cfg.setup.hmac before result.2 prior
        (source_kem_frame cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle before result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.actual_word_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.actual_word_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.source_low_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.source_low_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.source_word_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.source_word_inv
