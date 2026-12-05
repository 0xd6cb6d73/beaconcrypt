-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOwnershipDriver
/-! Actual replay-aware retention from an empty reached consumed-ID list allocates the current session ordinal and appends the exact root-reference capability. The original current frontend, native mask, World/provider state, receipt log and root cache remain in the complete retained result; emptiness is a local store fact to derive from the same actual prior prefix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Empty actual consumed IDs derive fresh insertion and the exact retained current ordinal, capability and pin/control internally. -/
theorem retained_empty_fields (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (before : StateH n source P KemSK)
    (empty : before.1.1.server.consumed = []) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult ready before).1 = .ok (some before.1.1.server.sessions.length) ∧
      (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult ready before).2.1.1.server.sessions = before.1.1.server.sessions ++ [some ready] ∧
      (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult ready before).2.1.1.server.pin = before.1.1.server.pin ∧
      (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult ready before).2.1.1.server.control = before.1.1.server.control := by
  have absent : (frontendPartH before.1.1.server).consumed.contains
      (PqxdhRefinement.absBytes ready.agreement.pending.registration_id.bytes) = false := by
    change before.1.1.server.consumed.contains _ = false
    rw [empty]
    rfl
  have consumed := RegistrationReplaySchedule.consume_fresh
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots ready)
    (frontendPartH before.1.1.server).consumed absent
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain, consumed]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The same actual retention run in any cell World has a supported current-ordinal append with every actual poststate field retained. -/
theorem retain_empty_supported (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (before : StateH n source P KemSK)
    (empty : before.1.1.server.consumed = [])
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) :
    ∃ after, (.ok (some before.1.1.server.sessions.length), after) ∈ support
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl crypto world stop + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins) ((retainReferenceH ready).run before)) ∧
      after.1.1.server.sessions = before.1.1.server.sessions ++ [some ready] ∧
      after.1.1.server.pin = before.1.1.server.pin ∧ after.1.1.server.control = before.1.1.server.control := by
  have fields := retained_empty_fields ready before empty
  refine ⟨(RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult ready before).2, ?_, fields.2⟩
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_run, simulateQ_pure, mem_support_pure_iff]
  exact Prod.ext fields.1.symm rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retained_empty_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retained_empty_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retain_empty_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retain_empty_supported
