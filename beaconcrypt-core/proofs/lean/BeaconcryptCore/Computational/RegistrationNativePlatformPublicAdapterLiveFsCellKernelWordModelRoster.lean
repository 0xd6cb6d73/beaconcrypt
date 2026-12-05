-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint
/-! Exact one-use symbolic roster transition at the actual native retain operation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRoster
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint (referenceServer)
variable {n : Nat} {World : Type}

/-- Actual successful native retention is exactly the same roster update on the reference token, privately restored with the current root map. -/
theorem retain_source (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (render : World → RegistrationServerRootCompiler.Local n)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (after : RegistrationServerFrontendCompiler.State n) (handle : Nat)
    (value : roots binding.root.key = binding.accepted.root.bytes)
    (supported : (.ok (some handle), after) ∈ support ((RegistrationServerNativeSource.retain created binding.accepted).run
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots render before))) :
    ∃ next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World,
      (.ok (some handle), next) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained (referenceServer binding)).run before) ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots render next = after ∧
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference next handle = some binding.root.key := by
  have source := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.native_retain roots render (referenceServer binding) before created
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer_native binding roots value] at source
  rw [← source, support_map, Set.mem_image] at supported
  obtain ⟨⟨reply, next⟩, called, same⟩ := supported
  simp only [Prod.map_def, id_eq, Prod.mk.injEq] at same
  obtain ⟨replyEq, stateEq⟩ := same
  subst reply
  refine ⟨next, called, stateEq, ?_⟩
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained, StateT.run] at called
  cases retained : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain (referenceServer binding) before with
  | fail error => simp [retained] at called
  | div => simp [retained] at called
  | ok result =>
    rcases result with ⟨answer, afterStore⟩
    simp only [retained, mem_support_pure_iff, Prod.mk.injEq, RustM.ok.injEq] at called
    obtain ⟨answerEq, storeEq⟩ := called
    subst answer
    subst afterStore
    exact (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference
      (referenceServer binding) before next handle retained).2


/-- Actual one-use handle consumption preserves reference provenance and returns the exact native token under private restoration. -/
theorem take_source (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (render : World → RegistrationServerRootCompiler.Local n) (handle : Nat)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (prior : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo before) :
    Prod.map (Option.map (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token memo.roots))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore memo.roots render)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before) =
      RegistrationServerSdkSource.take handle (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore memo.roots render before) ∧
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).2 ∧
    ∀ ready, (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).1 = some ready → ready.reference ∈ memo.used :=
  ⟨RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take_source memo.roots render handle before,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.take memo handle before prior⟩


/-- A successful reference-store retain preserves the recorded-reference invariant for all tokens. -/
theorem retain_referenced (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World) (handle : Nat)
    (prior : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo before)
    (recorded : ready.reference ∈ memo.used)
    (supported : (.ok (some handle), after) ∈ support ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run before)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo after := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained, StateT.run] at supported
  cases retained : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready before with
  | fail error => simp [retained] at supported
  | div => simp [retained] at supported
  | ok result =>
    rcases result with ⟨answer, next⟩
    cases answer with
    | none => simp [retained] at supported
    | some allocated =>
      simp only [retained, mem_support_pure_iff, Prod.mk.injEq, RustM.ok.injEq, Option.some.injEq] at supported
      obtain ⟨sameHandle, sameState⟩ := supported
      subst allocated
      subst after
      exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.retain memo ready before (.ok (some handle, next)) prior recorded retained

#guard_full_output_values retain_referenced includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.retain]
#guard_full_output_values take_source includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take_source, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.take]
#guard_full_output_values retain_source includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.native_retain, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelJoint.referenceServer_native, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.retain_reference]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRoster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRoster.retain_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRoster.retain_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRoster.take_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRoster.take_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRoster.retain_referenced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelRoster.retain_referenced
