-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsBuildLeaves

/-! The exact original full-run first-record equation supplies its internal allocator/query/writer state association. The actual client retains every refusal/outcome and needs no source or size certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E : Type}
variable (decode : RawDecoder)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
variable (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)

/-- The literal first-record client retains its exact material-dependent hash/seal allowance and all original changing states. -/
theorem build_initial_exact_class (kind : QueryClass) (before : State n source P KemSK) :
    ((Initial.wordClient decode allocation writer value).run before).IsQueryBoundP
      (servicePredicate kind) (sealingCost kind value.material) := by
  rw [Initial.client_word_run]
  exact build_word_prepare_class kind decode allocation writer value _ before

/-- Every material case gives at most one first seal and one hash, with no raw opening and no admission premise. -/
theorem build_initial_class (kind : QueryClass) (before : State n source P KemSK) :
    ((Initial.wordClient decode allocation writer value).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .raw => 0 | _ => 1) := by
  apply (build_initial_exact_class decode allocation writer value kind before).mono
  cases kind <;> cases value.material <;> simp [sealingCost]

/-- Every submitted first-record plaintext is structurally bounded by Usize.max, including any actual returned allocation slice. -/
theorem build_initial_fits (before : State n source P KemSK) :
    ((Initial.wordClient decode allocation writer value).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  rw [Initial.client_word_run]
  exact build_word_prepare_fits decode allocation writer value _ before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_initial_exact_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_initial_exact_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_initial_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_initial_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_initial_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_initial_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_initial_exact_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_word_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_prepare_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_initial_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_initial_exact_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_initial_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_word_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_prepare_fits]
