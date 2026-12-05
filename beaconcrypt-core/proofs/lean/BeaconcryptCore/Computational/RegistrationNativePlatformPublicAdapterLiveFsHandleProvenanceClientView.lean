-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceClientOrigins
/-! The actual source view callback applies only the original native mask and returns the matching pre-low token view. Its source invariant and constructor coordinates are derived internally before a Build can consume the token. -/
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

def maskWordO (before : WordStateO n source P KemSK) : WordStateO n source P KemSK :=
  (((maskNativeH before.1.1.1, before.1.1.2), before.1.2), before.2)

theorem maskWordO_inv (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (before : WordStateO n source P KemSK) (prior : WordInvO hmac index before) :
    WordInvO hmac index (maskWordO before) :=
  wordInvO_frame hmac index before.1 ((maskNativeH before.1.1.1, before.1.1.2), before.1.2) before.2 prior (mask_frame before.1)

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem wordO_view_run (before : WordStateO n source P KemSK) :
    (wordO cfg index target .view).run before =
      pure (tagViewH before.2 (viewH (maskWordO before).1.1.1), maskWordO before) := by
  simp only [wordO, wordH, viewQueryH, StateT.run, map_pure]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.maskWordO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.maskWordO
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.maskWordO_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.maskWordO_inv
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO_view_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wordO_view_run
