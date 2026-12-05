import BeaconcryptCore.Computational.AdaptiveCtxSharedModePreparation
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputPublicBounds

/-! Additive full-output integrity and exact resource bounds through the existing prepared shared-key family simulation. -/
open OracleComp OracleSpec ENNReal
set_option warningAsError true
set_option autoImplicit false
namespace BeaconcryptCore.Computational.AdaptiveCtxFullOutputSharedPreparation
open CtxRomAuth AdaptiveCtxQueryBounds AdaptiveCtxSharedModeFamily AdaptiveCtxSharedModeBounds AdaptiveCtxSharedModes
open AdaptiveCtxReceive hiding wrapped initialState
open AdaptiveCtxSharedModePreparation CtxNonceAeadIntCtxt CtxNonceAeadIndDollarValidation
open AdaptiveCtxSharedFamilyBounds (SelectedPlaintextBound)

theorem prepared_integrity_bound {Context : Type} {count : Nat}
    (prepare : ProbComp (Prepared Context count)) (selectedDecode : RawDecoder)
    (real : Fin count → Bool) (decode : Fin count → RawDecoder) (c : Pqxdh.Crypto)
    (fallback : ModifiedNonceAeadForgery) (client : Context → OracleComp (FamilySpec count) Bool)
    (qHash qSeal qRaw : Nat)
    (hashBound : ∀ context, (client context).IsQueryBoundP (HashRoute real) qHash)
    (sealBound : ∀ context, (client context).IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : ∀ context, (client context).IsQueryBoundP (TargetClass IsRawQuery) qRaw)
    (small : qSeal < 2 ^ 96) :
    ENNReal.ofReal (((fun result => result.2.1) <$> source prepare true selectedDecode real decode c client).boolDistance
      ((fun result => result.2.1) <$> source prepare false selectedDecode real decode c client)) ≤
      ENNReal.ofReal (modifiedNonceAeadINDDollarAdvantage c
        (AdaptiveCtxFullOutputValidation.validationReduction selectedDecode c (decisionClient prepare real decode c client) qHash)) +
      (qHash : ℝ≥0∞) * (((2 ^ 384 : Nat) : ℝ≥0∞))⁻¹ +
      2 * ∑ index ∈ Finset.range qRaw, modifiedNonceAeadINTCTXTAdvantage c
        (AdaptiveRawNonceAead.indexedReduction (baseDecoder selectedDecode) fallback
          (AdaptiveCtxReceive.wrapped selectedDecode (decisionClient prepare real decode c client)) index) +
      (qRaw : ℝ≥0∞) / (2 ^ 512 : Nat) := by
  have hashes := decision_class_bound prepare real decode c client SourceHash
    (fun _ => by simp [SourceHash]) qHash
    (fun prepared => wrapped_hash_bound real decode c prepared.keys (client prepared.context) qHash (hashBound _) _)
  have seals := decision_class_bound prepare real decode c client SourceSeal
    (fun _ => by simp [SourceSeal]) qSeal
    (fun prepared => wrapped_target_bound real decode c prepared.keys SourceSeal
      AdaptiveCtxSharedTarget.forward_seal_class (client prepared.context) qSeal (sealBound _) _)
  have raws := decision_class_bound prepare real decode c client IsRawQuery
    (fun _ => by simp [IsRawQuery]) qRaw
    (fun prepared => wrapped_target_bound real decode c prepared.keys IsRawQuery
      AdaptiveCtxSharedTarget.forward_raw_class (client prepared.context) qRaw (rawBound _) _)
  have bound := AdaptiveCtxFullOutputPublicBounds.canonical_replay_advantage_bound selectedDecode c fallback
    (decisionClient prepare real decode c client) qHash qSeal qRaw hashes seals raws small
  have trueEq := prepared_view_eq prepare true selectedDecode real decode c client
  have falseEq := prepared_view_eq prepare false selectedDecode real decode c client
  rw [real_view_eq] at trueEq
  rw [replay_view_eq] at falseEq
  have trueMass :
      𝒟[(fun result => result.2.1) <$> source prepare true selectedDecode real decode c client] {true} =
        𝒟[AdaptiveCtxPrivacyGuard.canonicalView selectedDecode c
          (decisionClient prepare real decode c client)] {true} := by
    rw [EvalDistEq.evalDist_eq trueEq]
  have falseMass :
      𝒟[(fun result => result.2.1) <$> source prepare false selectedDecode real decode c client] {true} =
        𝒟[AdaptiveCtxPrivacyGuard.replayView selectedDecode c
          (decisionClient prepare real decode c client)] {true} := by
    rw [EvalDistEq.evalDist_eq falseEq]
  simpa only [ProbComp.boolDistance, trueMass, falseMass] using bound

theorem prepared_reduction_bounds {Context : Type} {count : Nat}
    (prepare : ProbComp (Prepared Context count)) (selectedDecode : RawDecoder)
    (real : Fin count → Bool) (decode : Fin count → RawDecoder) (c : Pqxdh.Crypto)
    (client : Context → OracleComp (FamilySpec count) Bool)
    (setupCount qUniform qPrivate qHash qSeal qRaw : Nat) (setupBound : prepare.IsTotalQueryBound setupCount)
    (uniformBound : ∀ context, (client context).IsQueryBoundP UniformRoute qUniform)
    (privateBound : ∀ context, (client context).IsQueryBoundP (PrivateRoute real) qPrivate)
    (hashBound : ∀ context, (client context).IsQueryBoundP (HashRoute real) qHash)
    (sealBound : ∀ context, (client context).IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : ∀ context, (client context).IsQueryBoundP (TargetClass IsRawQuery) qRaw)
    (fallback : ModifiedNonceAeadForgery) (index : Nat) :
    (AdaptiveRawNonceAead.indexedReduction (baseDecoder selectedDecode) fallback
      (AdaptiveCtxReceive.wrapped selectedDecode (decisionClient prepare real decode c client)) index).main.IsQueryBoundP
        AdaptiveRawNonceAead.IsPrimitiveUniformQuery (setupCount + (qUniform + 64 * qPrivate) + 64 * (qHash + qSeal + qRaw)) ∧
    (AdaptiveRawNonceAead.indexedReduction (baseDecoder selectedDecode) fallback
      (AdaptiveCtxReceive.wrapped selectedDecode (decisionClient prepare real decode c client)) index).MakesAtMostSealQueries qSeal ∧
    (AdaptiveCtxFullOutputValidation.validationReduction selectedDecode c (decisionClient prepare real decode c client) qHash).main.IsQueryBoundP AdaptiveRawNonceAead.IsPrimitiveUniformQuery (setupCount + (qUniform + 64 * qPrivate) + 64 * (qHash + qSeal + qRaw)) ∧
    (AdaptiveCtxFullOutputValidation.validationReduction selectedDecode c (decisionClient prepare real decode c client) qHash).main.IsQueryBoundP IsModifiedNonceAeadSealQuery (qSeal + 1) ∧
    (AdaptiveCtxPrivacyGuard.viewReduction selectedDecode (decisionClient prepare real decode c client)).main.IsQueryBoundP AdaptiveRawNonceAead.IsPrimitiveUniformQuery (setupCount + (qUniform + 64 * qPrivate) + 64 * (qHash + qSeal + qRaw)) ∧
    (AdaptiveCtxPrivacyGuard.viewReduction selectedDecode (decisionClient prepare real decode c client)).main.IsQueryBoundP IsModifiedNonceAeadSealQuery qSeal := by
  have bounds := prepared_decision_budgets prepare real decode c client setupCount qUniform qPrivate qHash qSeal qRaw
    setupBound uniformBound privateBound hashBound sealBound rawBound
  have forger := AdaptiveCtxQueryBounds.indexedReduction_bounds selectedDecode fallback
    (decisionClient prepare real decode c client) (setupCount + (qUniform + 64 * qPrivate)) qHash qSeal qRaw index
      bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2
  exact ⟨forger.1, forger.2,
    AdaptiveCtxFullOutputValidation.validationReduction_uniform_bound selectedDecode c (decisionClient prepare real decode c client)
      (setupCount + (qUniform + 64 * qPrivate)) qHash qSeal qRaw bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2,
    AdaptiveCtxFullOutputValidation.validationReduction_seal_bound selectedDecode c (decisionClient prepare real decode c client)
      qHash qSeal bounds.2.2.1,
    AdaptiveCtxPrivacyQueryBounds.viewReduction_uniform_bound selectedDecode (decisionClient prepare real decode c client)
      (setupCount + (qUniform + 64 * qPrivate)) qHash qSeal qRaw bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2,
    AdaptiveCtxPrivacyQueryBounds.viewReduction_seal_bound selectedDecode (decisionClient prepare real decode c client)
      qSeal bounds.2.2.1⟩

/-- Every complete real or random ordinary challenger pays its key or body/tag generation costs. -/
theorem prepared_experiment_bounds {Context : Type} {count : Nat}
    (prepare : ProbComp (Prepared Context count)) (selectedDecode : RawDecoder)
    (real : Fin count → Bool) (decode : Fin count → RawDecoder) (c : Pqxdh.Crypto)
    (client : Context → OracleComp (FamilySpec count) Bool)
    (setupCount qUniform qPrivate qHash qSeal qRaw : Nat) (setupBound : prepare.IsTotalQueryBound setupCount)
    (uniformBound : ∀ context, (client context).IsQueryBoundP UniformRoute qUniform)
    (privateBound : ∀ context, (client context).IsQueryBoundP (PrivateRoute real) qPrivate)
    (hashBound : ∀ context, (client context).IsQueryBoundP (HashRoute real) qHash)
    (sealBound : ∀ context, (client context).IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : ∀ context, (client context).IsQueryBoundP (TargetClass IsRawQuery) qRaw)
    (qBytes : Nat) (bytesBound : ∀ context, SelectedPlaintextBound (client context) qBytes) :
    (modifiedNonceAeadINDDollarRealExp c (AdaptiveCtxFullOutputValidation.validationReduction selectedDecode c (decisionClient prepare real decode c client) qHash)).IsTotalQueryBound (32 + (setupCount + (qUniform + 64 * qPrivate) + 64 * (qHash + qSeal + qRaw))) ∧
    (modifiedNonceAeadINDDollarRandomExp (AdaptiveCtxFullOutputValidation.validationReduction selectedDecode c (decisionClient prepare real decode c client) qHash)).IsTotalQueryBound (setupCount + (qUniform + 64 * qPrivate) + 64 * (qHash + qSeal + qRaw) + (qBytes + 32) + 16 * (qSeal + 1)) ∧
    (modifiedNonceAeadINDDollarRealExp c (AdaptiveCtxPrivacyGuard.viewReduction selectedDecode (decisionClient prepare real decode c client))).IsTotalQueryBound (32 + (setupCount + (qUniform + 64 * qPrivate) + 64 * (qHash + qSeal + qRaw))) ∧
    (modifiedNonceAeadINDDollarRandomExp (AdaptiveCtxPrivacyGuard.viewReduction selectedDecode (decisionClient prepare real decode c client))).IsTotalQueryBound (setupCount + (qUniform + 64 * qPrivate) + 64 * (qHash + qSeal + qRaw) + qBytes + 16 * qSeal) := by
  have bounds := prepared_decision_budgets prepare real decode c client setupCount qUniform qPrivate qHash qSeal qRaw
    setupBound uniformBound privateBound hashBound sealBound rawBound
  have bytes := prepared_decision_plaintext prepare real decode c client qBytes bytesBound
  exact ⟨AdaptiveCtxFullOutputValidation.validationReal_uniform_bound selectedDecode c (decisionClient prepare real decode c client)
    (setupCount + (qUniform + 64 * qPrivate)) qHash qSeal qRaw bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2,
    AdaptiveCtxFullOutputQueryBounds.validationRandom_uniform_bound selectedDecode c (decisionClient prepare real decode c client)
      (setupCount + (qUniform + 64 * qPrivate)) qHash qSeal qRaw qBytes bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2 bytes,
    AdaptiveCtxPrivacyQueryBounds.viewReal_uniform_bound selectedDecode c (decisionClient prepare real decode c client)
      (setupCount + (qUniform + 64 * qPrivate)) qHash qSeal qRaw bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2,
    AdaptiveCtxPrivacyQueryBounds.viewRandom_uniform_bound selectedDecode (decisionClient prepare real decode c client)
      (setupCount + (qUniform + 64 * qPrivate)) qHash qSeal qRaw qBytes bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2 bytes⟩

end BeaconcryptCore.Computational.AdaptiveCtxFullOutputSharedPreparation

/-- info: 'BeaconcryptCore.Computational.AdaptiveCtxFullOutputSharedPreparation.prepared_integrity_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.AdaptiveCtxFullOutputSharedPreparation.prepared_integrity_bound
/-- info: 'BeaconcryptCore.Computational.AdaptiveCtxFullOutputSharedPreparation.prepared_reduction_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.AdaptiveCtxFullOutputSharedPreparation.prepared_reduction_bounds
/-- info: 'BeaconcryptCore.Computational.AdaptiveCtxFullOutputSharedPreparation.prepared_experiment_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.AdaptiveCtxFullOutputSharedPreparation.prepared_experiment_bounds
