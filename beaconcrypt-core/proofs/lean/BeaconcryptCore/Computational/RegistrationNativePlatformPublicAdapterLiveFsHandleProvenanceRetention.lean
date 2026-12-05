-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceServerReceipt
/-! Actual replay-aware retention preserves the exact recorded root occurrence and appends its successful retained reference at the original source token index. -/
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

theorem retain_fields (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) (result : RustM (Option Nat) × StateH n source P KemSK)
    (supported : result ∈ support ((retainReferenceH ready).run before)) :
    result.2.1.1.roots = before.1.1.roots ∧ result.2.1.2.2 = before.1.2.2 ∧ result.2.2 = before.2 := by
  rw [retain_reference_run ready before, mem_support_pure_iff] at supported
  subst result
  cases raw : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready (frontendPartH before.1.1.server) with
  | fail error => simp [retainedResult, raw, maskNativeH]
  | div => simp [retainedResult, raw, maskNativeH]
  | ok value => cases value; simp [retainedResult, raw, maskNativeH]

private theorem store_success {World : Type}
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World) (token : Nat)
    (returned : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready before = .ok (some token, after)) :
    token = before.sessions.length ∧ after.sessions = before.sessions ++ [some ready] := by
  by_cases replayed : before.consumed.contains (PqxdhRefinement.absBytes ready.agreement.pending.registration_id.bytes) = true
  · simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain,
      RegistrationReplaySchedule.consume_replayed
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots ready) before.consumed replayed] at returned
    cases (congrArg Prod.fst (RustM.ok.inj returned))
  · have absent : before.consumed.contains (PqxdhRefinement.absBytes ready.agreement.pending.registration_id.bytes) = false :=
      Bool.eq_false_iff.mpr replayed
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain,
      RegistrationReplaySchedule.consume_fresh
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots ready) before.consumed absent] at returned
    have same := Prod.mk.inj (RustM.ok.inj returned)
    exact ⟨(Option.some.inj same.1).symm, (congrArg (fun value => value.sessions) same.2).symm⟩


theorem retain_success (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) (result : RustM (Option Nat) × StateH n source P KemSK) (token : Nat)
    (supported : result ∈ support ((retainReferenceH ready).run before))
    (successful : result.1 = .ok (some token)) :
    token = before.1.1.server.sessions.length ∧
      result.2.1.1.server.sessions = before.1.1.server.sessions ++ [some ready] := by
  rw [retain_reference_run ready before, mem_support_pure_iff] at supported
  subst result
  cases raw : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready (frontendPartH before.1.1.server) with
  | fail error => simp [retainedResult, raw] at successful
  | div => simp [retainedResult, raw] at successful
  | ok value =>
    rcases value with ⟨reply, after⟩
    have success : reply = some token := RustM.ok.inj (by simpa only [retainedResult, raw] using successful)
    subst reply
    have stored := store_success ready (frontendPartH before.1.1.server) after token raw
    refine ⟨stored.1, ?_⟩
    unfold retainedResult
    rw [raw]
    exact stored.2


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.retain_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.retain_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.retain_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.retain_success
