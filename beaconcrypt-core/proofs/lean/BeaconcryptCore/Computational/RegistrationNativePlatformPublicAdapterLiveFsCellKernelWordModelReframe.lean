-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRosterAmbient
/-! Reconstruct a private reference roster after a real operation that preserves native Server sessions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReframe
variable {n : Nat} {World : Type}

/-- If an actual Server operation preserves the already-restored sessions, its whole reached state has an exact private reference restoration. -/
theorem reframe (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (after : RegistrationServerFrontendCompiler.State n)
    (same : after.sessions = (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots render store).sessions) :
    ∃ next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n),
      next.sessions = store.sessions ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots id next = after := by
  refine ⟨⟨after.control, after.pin, after.consumed, store.sessions, after.world⟩, rfl, ?_⟩
  cases after
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, id_eq] at same ⊢
  cases same
  rfl

/-- Reframing never adds an unrecorded root reference. -/
theorem referenced (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State (RegistrationServerRootCompiler.Local n))
    (prior : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo before)
    (same : after.sessions = before.sessions) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo after := by
  intro ready found
  apply prior ready
  simpa only [same] using found

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReframe
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReframe.reframe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReframe.reframe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReframe.referenced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelReframe.referenced
