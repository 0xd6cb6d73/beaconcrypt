-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceOuterFields
/-! Same-index survivors retain their actual symbolic-reference tags. Permanent source logs only append, so consumed tokens may keep stale ghost tags without losing chronological provenance. -/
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

open PqxdhCorrelatedExtractFamily (Message)

theorem tokenOrigins_survivors (before after : StateH n source P KemSK) (tags : Nat → Option Message)
    (prior : TokenOrigins before tags)
    (survives : ∀ (token : Nat) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server), after.1.1.server.sessions[token]? = some (some ready) →
      before.1.1.server.sessions[token]? = some (some ready))
    (appended : ∃ suffix, after.1.2.2 = before.1.2.2 ++ suffix) : TokenOrigins after tags := by
  constructor
  · exact fun token ready live => prior.live token ready (survives token ready live)
  · intro token coordinate tagged
    obtain ⟨suffix, reads⟩ := appended
    simp only [reads, labelsH, List.filterMap_append]
    exact List.mem_append_left _ (prior.logged token coordinate tagged)

theorem tokenOrigins_frame (before after : StateH n source P KemSK) (tags : Nat → Option Message)
    (prior : TokenOrigins before tags) (actual : ReferenceFrame before after) : TokenOrigins after tags :=
  tokenOrigins_survivors before after tags prior
    (fun token ready live => by simpa only [actual.sessions] using live)
    ⟨[], by simpa only [List.append_nil] using actual.reads⟩

theorem tokenOrigins_progress (index : Nat) (before after : List (Option Handle) × StateH n source P KemSK)
    (tags : Nat → Option Message) (prior : TokenOrigins before.2 tags)
    (actual : ReceiptProgress index before after)
    (sessions : after.2.1.1.server.sessions = before.2.1.1.server.sessions) : TokenOrigins after.2 tags := by
  apply tokenOrigins_survivors before.2 after.2 tags prior
  · intro token ready live
    simpa only [sessions] using live
  · obtain ⟨suffix, reads, _observed⟩ := actual.appended
    exact ⟨suffix, reads⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenOrigins_survivors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenOrigins_survivors

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenOrigins_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenOrigins_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenOrigins_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenOrigins_progress
