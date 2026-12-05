-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceObservedNone
/-! The deterministic handle report and token-tag update retain the original final-entry Accept rule. Fresh slots receive their exact reference tag, including a literal None, while older same-index references keep their tags. -/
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

open PqxdhCorrelatedExtractFamily (Message)

abbrev ReportH := List (Option Handle × Option Message)

def acceptTagH (accepted : Option Nat) (reported : ReportH) (tags : Nat → Option Message) : Nat → Option Message :=
  match accepted with
  | some token => Function.update tags token (reported.getLast?.bind Prod.snd)
  | none => tags

def tokenUpdateH : (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) →
    RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query → ReportH →
      (Nat → Option Message) → (Nat → Option Message)
  | .inl (.inr (.accept _)), reply, reported, tags => acceptTagH reply reported tags
  | _, _, _, tags => tags

theorem tokenOrigins_append (before after : StateH n source P KemSK) (tags : Nat → Option Message)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (prior : TokenOrigins before tags)
    (sessions : after.1.1.server.sessions = before.1.1.server.sessions ++ [some ready])
    (appended : ∃ suffix, after.1.2.2 = before.1.2.2 ++ suffix)
    (newLogged : ∀ coordinate, keyTag ready.reference = some coordinate → coordinate ∈ labelsH after.1.2.2) :
    TokenOrigins after (Function.update tags before.1.1.server.sessions.length (keyTag ready.reference)) := by
  constructor
  · intro slot previous live
    rw [sessions] at live
    rcases append_slot before.1.1.server.sessions ready slot previous live with ⟨earlier, original⟩ | ⟨same, equal⟩
    · rw [Function.update_of_ne (by omega : slot ≠ before.1.1.server.sessions.length)]
      exact prior.live slot previous original
    · subst slot
      subst previous
      exact Function.update_self _ _ _
  · intro slot coordinate tagged
    by_cases same : slot = before.1.1.server.sessions.length
    · subst slot
      rw [Function.update_self] at tagged
      exact newLogged coordinate tagged
    · rw [Function.update_of_ne same] at tagged
      obtain ⟨suffix, reads⟩ := appended
      simp only [reads, labelsH, List.filterMap_append]
      exact List.mem_append_left _ (prior.logged slot coordinate tagged)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ReportH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ReportH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.acceptTagH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.acceptTagH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenUpdateH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenUpdateH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenOrigins_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tokenOrigins_append
