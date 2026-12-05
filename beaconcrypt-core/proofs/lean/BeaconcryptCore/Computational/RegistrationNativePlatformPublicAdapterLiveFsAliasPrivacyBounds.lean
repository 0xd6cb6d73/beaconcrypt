-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacyProbe

/-! Exact resource bills of the analysis-only candidate suffix.

Each candidate contributes one selected public CTX hash query. The suffix makes no selected seal or raw receive request and carries no plaintext, so those original bounds remain unchanged. The hash bill uses only the original run's reachable candidate-count bound. -/

open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownKeys AdaptiveCtxDynamicKnownBounds

/-- Exactly one counted selected public hash is allowed per candidate. -/
theorem probeAll_hash_bound (cs : List CtxKey) : (probeAll cs).IsQueryBoundP HashRoute cs.length := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    simp [probeAll, isQueryBoundP_query_bind_iff, HashRoute, SourceHash, ih]

/-- A query class excluding selected public probes is never charged by the suffix. -/
theorem probeAll_free_bound (p : Spec.Domain → Prop) [DecidablePred p]
    (unavailable : ∀ c : CtxKey, ¬p (.inl (.inl (.inr (.inl ((), probeInput c))))))
    (cs : List CtxKey) (q : Nat) : (probeAll cs).IsQueryBoundP p q := by
  induction cs with
  | nil => trivial
  | cons c cs ih => simp [probeAll, isQueryBoundP_query_bind_iff, unavailable, ih]

/-- Candidate public inputs carry no selected plaintext bytes, at every existing byte allowance. -/
theorem probeAll_plaintext_bound (cs : List CtxKey) (bytes : Nat) : PlaintextBound (probeAll cs) bytes := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    simpa [probeAll, PlaintextBound, isQueryBound_query_bind_iff, PlaintextCost,
      AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost] using (fun _ : CtxDigest => ih)

/-- Appending all reachable candidates adds at most one selected public hash per candidate. -/
theorem probing_hash_bound {R : Type} (run : OracleComp Spec R) (cands : R → List CtxKey)
    (decision : R → Bool) (q k : Nat) (runBound : run.IsQueryBoundP HashRoute q)
    (count : ∀ r ∈ support run, (cands r).length ≤ k) :
    (probingClient run cands decision).IsQueryBoundP HashRoute (q + k) := by
  rw [probingClient, isQueryBoundP_map_iff]
  unfold probing
  refine isQueryBoundP_bind runBound ?_
  intro r hr
  simpa only [bind_pure_comp, isQueryBoundP_map_iff] using (probeAll_hash_bound (cands r)).mono (count r hr)

/-- Query classes excluding the literal probe requests retain their original allowance. -/
theorem probing_free_bound {R : Type} (p : Spec.Domain → Prop) [DecidablePred p]
    (unavailable : ∀ c : CtxKey, ¬p (.inl (.inl (.inr (.inl ((), probeInput c))))))
    (run : OracleComp Spec R) (cands : R → List CtxKey) (decision : R → Bool) (q : Nat)
    (runBound : run.IsQueryBoundP p q) : (probingClient run cands decision).IsQueryBoundP p q := by
  rw [probingClient, isQueryBoundP_map_iff]
  have suffix : ∀ r ∈ support run, (do probeAll (cands r); pure r).IsQueryBoundP p 0 := by
    intro r _
    simpa only [bind_pure_comp, isQueryBoundP_map_iff] using probeAll_free_bound p unavailable (cands r) 0
  simpa only [probing, Nat.add_zero] using isQueryBoundP_bind runBound suffix

/-- Candidate probing adds no selected seal request. -/
theorem probing_seal_bound {R : Type} (run : OracleComp Spec R) (cands : R → List CtxKey)
    (decision : R → Bool) (q : Nat) (runBound : run.IsQueryBoundP (TargetClass SourceSeal) q) :
    (probingClient run cands decision).IsQueryBoundP (TargetClass SourceSeal) q := by
  exact probing_free_bound (TargetClass SourceSeal) (fun _ => by simp [TargetClass, SourceSeal])
    run cands decision q runBound

/-- Candidate probing adds no selected raw receive request. -/
theorem probing_raw_bound {R : Type} (run : OracleComp Spec R) (cands : R → List CtxKey)
    (decision : R → Bool) (q : Nat) (runBound : run.IsQueryBoundP (TargetClass IsRawQuery) q) :
    (probingClient run cands decision).IsQueryBoundP (TargetClass IsRawQuery) q := by
  exact probing_free_bound (TargetClass IsRawQuery) (fun _ => by simp [TargetClass, IsRawQuery])
    run cands decision q runBound

/-- Public candidate inputs add no plaintext to the original selected-seal byte allowance. -/
theorem probing_plaintext_bound {R : Type} (run : OracleComp Spec R) (cands : R → List CtxKey)
    (decision : R → Bool) (bytes : Nat) (runBound : PlaintextBound run bytes) :
    PlaintextBound (probingClient run cands decision) bytes := by
  unfold PlaintextBound probingClient at *
  rw [isQueryBound_map_iff]
  have suffix : ∀ r : R, (do probeAll (cands r); pure r).IsQueryBound 0
      (fun query available => PlaintextCost query ≤ available)
      (fun query available => available - PlaintextCost query) := by
    intro r
    simpa only [PlaintextBound, bind_pure_comp, isQueryBound_map_iff] using probeAll_plaintext_bound (cands r) 0
  have combined := isQueryBound_bind (· + ·)
    (fun query a b n hn => by constructor <;> omega)
    (fun query a b n hn => by constructor <;> omega) runBound suffix
  simpa only [probing, Nat.add_zero] using combined

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probeAll_hash_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probeAll_hash_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probeAll_free_bound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probeAll_free_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probeAll_plaintext_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probeAll_plaintext_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_hash_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_hash_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_free_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_free_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_seal_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_raw_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_raw_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_plaintext_bound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_plaintext_bound
