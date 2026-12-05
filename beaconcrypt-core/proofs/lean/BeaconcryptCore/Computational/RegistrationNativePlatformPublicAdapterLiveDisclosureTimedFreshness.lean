-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness
/-! Final freshness bookkeeping separates terminal material knowledge from pre-authentication authority knowledge. Both source rules and already available public facts carry genuine source-boundary ordinals; future recipes and facts cannot retroactively establish earlier signing authority. Actual internal source assembly of these finite timed collections remains a separate source-transport obligation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value Rule Derivable normalize)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness (Target MaterialFresh AuthorityFresh known beforeAuthentication blocked)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology (Receipt)
variable {source : RegistrationNativeMldsa.Source} {KemSK A : Type}

/-- The ordinal is the completed source-callback count at which this fact or dependency becomes available. Source read receipts use that same clock. -/
structure Timed (A : Type) where
  sourceOrdinal : Nat
  value : A

def all (items : List (Timed A)) : List A := items.map Timed.value

def earlier (cutoff : Nat) (items : List (Timed A)) : List A :=
  (items.filter (fun item => item.sourceOrdinal < cutoff)).map Timed.value

def Fresh (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (Timed (Rule source KemSK))) (facts : List (Timed (Value source KemSK)))
    (target : Target source) (reads : List (Receipt source KemSK)) : Prop :=
  MaterialFresh crypto (all rules) (all facts) target reads ∧
    AuthorityFresh (earlier target.authenticated rules) (earlier target.authenticated facts) target reads

/-- Before authentication, both the source rules and public facts are cut at the same actual source ordinal as the read history. -/
theorem authority_prefix (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (Timed (Rule source KemSK))) (facts : List (Timed (Value source KemSK)))
    (target : Target source) (reads : List (Receipt source KemSK)) :
    (Fresh crypto rules facts target reads →
      AuthorityFresh (earlier target.authenticated rules) (earlier target.authenticated facts) target reads) := fun fresh => fresh.2

/-- Later rules or public facts cannot retroactively enter the authenticator's earlier knowledge. -/
theorem late_entry (cutoff : Nat) (items : List (Timed A)) (item : Timed A)
    (later : cutoff ≤ item.sourceOrdinal) : earlier cutoff (items ++ [item]) = earlier cutoff items := by
  simp [earlier, Nat.not_lt.mpr later]

/-- Later rules, facts and signing-secret reads retain the exact pre-authentication authority condition. Terminal material reconstruction still sees every one of them. -/
theorem late_authority (rules : List (Timed (Rule source KemSK))) (facts : List (Timed (Value source KemSK)))
    (target : Target source) (reads : List (Receipt source KemSK)) (rule : Timed (Rule source KemSK))
    (fact : Timed (Value source KemSK)) (receipt : Receipt source KemSK)
    (lateRule : target.authenticated ≤ rule.sourceOrdinal) (lateFact : target.authenticated ≤ fact.sourceOrdinal)
    (lateRead : target.authenticated ≤ receipt.sourceOrdinal) :
    AuthorityFresh (earlier target.authenticated (rules ++ [rule])) (earlier target.authenticated (facts ++ [fact]))
        target (reads ++ [receipt]) ↔
      AuthorityFresh (earlier target.authenticated rules) (earlier target.authenticated facts) target reads := by
  rw [late_entry _ rules rule lateRule, late_entry _ facts fact lateFact]
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.late_authority _ _ target reads receipt lateRead

/-- Terminal material freshness retains every actual timed source rule and every available public fact, including later source computations. -/
theorem material_all (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (Timed (Rule source KemSK))) (facts : List (Timed (Value source KemSK)))
    (target : Target source) (reads : List (Receipt source KemSK)) (fresh : Fresh crypto rules facts target reads)
    (value : RatchetChain) (protectedValue : value ∈ blocked crypto target) :
    ¬ Derivable (all rules) (known (all facts) reads) (Value.bytes value) := fresh.1 value protectedValue

/-- An ML secret already exposed before authentication invalidates authority even if every later source field was erased. -/
theorem mldsa_before (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (Timed (Rule source KemSK))) (facts : List (Timed (Value source KemSK)))
    (target : Target source) (reads : List (Receipt source KemSK)) (secret : source.SigningKey)
    (authority : secret ∈ target.mlAuthorities) (receipt : Receipt source KemSK) (reached : receipt ∈ reads)
    (early : receipt.sourceOrdinal < target.authenticated) (returned : receipt.reply = some (.mldsa secret)) :
    ¬ Fresh crypto rules facts target reads := by
  intro fresh
  apply fresh.2.2 secret authority
  apply Derivable.given
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.normalized_known
    (earlier target.authenticated facts) (beforeAuthentication target reads) receipt
    (List.mem_filter.mpr ⟨reached, by simpa using early⟩)
  rw [returned]
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.mldsa_present secret

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.authority_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.authority_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.late_entry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.late_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.late_authority' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.late_authority

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.material_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.material_all

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.mldsa_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.mldsa_before
