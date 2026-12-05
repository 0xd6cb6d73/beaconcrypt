-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesTypedFrame
/-! Actual low frame callbacks retain the opaque invariant through the same raw parser and complete typed program. Supported interpreted results inherit the source-derived reference-field preservation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index parsed : Nat)

theorem low_frame_inv (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (belongs : queryClass (.low parsed query) = .frames) (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option Handle)) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before)
    (supported : result ∈ support ((lowH cfg index parsed query).run before)) : InvW cfg.setup.hmac result.2 := by
  simp only [lowH, runObservedH, StateT.run, support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  exact referenceFrame_inv cfg.setup.hmac before actual.2.2 prior
    (typed_program_frame cfg index _ _ (raw_frame_syntax parsed query belongs) ([], before) actual reached)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.low_frame_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.low_frame_inv
