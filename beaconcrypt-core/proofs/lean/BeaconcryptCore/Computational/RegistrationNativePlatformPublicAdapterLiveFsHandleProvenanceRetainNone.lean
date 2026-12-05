-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceTokenLookup
/-! Actual replay-aware retention can return no token only without adding a session slot. This follows from the concrete replay-membership split and the original public result decoder. -/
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
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

theorem retain_none_sessions (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) (result : RustM (Option Nat) × StateH n source P KemSK)
    (supported : result ∈ support ((retainReferenceH ready).run before))
    (noToken : RegistrationNativeRawAdapter.resultOption result.1 = none) :
    result.2.1.1.server.sessions = before.1.1.server.sessions := by
  rw [retain_reference_run ready before, mem_support_pure_iff] at supported
  subst result
  by_cases replayed : (frontendPartH before.1.1.server).consumed.contains (PqxdhRefinement.absBytes ready.agreement.pending.registration_id.bytes) = true
  · simp only [retainedResult, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain,
      RegistrationReplaySchedule.consume_replayed
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots ready) (frontendPartH before.1.1.server).consumed replayed]
    rfl
  · have absent : (frontendPartH before.1.1.server).consumed.contains (PqxdhRefinement.absBytes ready.agreement.pending.registration_id.bytes) = false :=
      Bool.eq_false_iff.mpr replayed
    simp only [retainedResult, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain,
      RegistrationReplaySchedule.consume_fresh
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots ready) (frontendPartH before.1.1.server).consumed absent,
      RegistrationNativeRawAdapter.resultOption, reduceCtorEq] at noToken

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.retain_none_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.retain_none_sessions
