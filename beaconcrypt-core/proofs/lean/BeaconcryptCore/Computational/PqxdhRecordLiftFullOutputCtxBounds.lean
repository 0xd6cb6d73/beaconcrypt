import BeaconcryptCore.Computational.PqxdhRecordLiftCtxModeBounds
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputPublicBounds

/-! Full-output validation bounds for the exact existing selected dynamic record experiment. -/
open OracleComp OracleSpec ENNReal
set_option warningAsError true
set_option autoImplicit false
namespace BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxSharedHash
open AdaptiveCtxSharedTarget AdaptiveCtxSharedReplayBounds PqxdhRecordLiftCtxModes PqxdhRecordLiftCtxModeBounds
open AdaptiveCtxDynamicKnownKeys (ReductionState initialReduction)
open CtxNonceAeadIntCtxt CtxNonceAeadIndDollarValidation

/-- The dynamic real/replay known-key experiment consumes the existing one-key CTX integrity comparison with actual validation and one forgery reduction for every possible raw attempt. -/
theorem selected_integrity (decode : RawDecoder) (c : Pqxdh.Crypto)
    (fallback : ModifiedNonceAeadForgery) (client : OracleComp Spec Bool)
    (qHash qSeal qRaw : Nat)
    (hashBound : client.IsQueryBoundP HashRoute qHash)
    (sealBound : client.IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : client.IsQueryBoundP (TargetClass IsRawQuery) qRaw)
    (small : qSeal < 2 ^ 96) :
    ENNReal.ofReal ((Prod.fst <$> sourceGame true decode c client).boolDistance
      (Prod.fst <$> sourceGame false decode c client)) ≤
      ENNReal.ofReal (modifiedNonceAeadINDDollarAdvantage c
        (AdaptiveCtxFullOutputValidation.validationReduction decode c (decisionClient c client) qHash)) +
      (qHash : ℝ≥0∞) * (((2 ^ 384 : Nat) : ℝ≥0∞))⁻¹ +
      2 * ∑ index ∈ Finset.range qRaw, modifiedNonceAeadINTCTXTAdvantage c
        (AdaptiveRawNonceAead.indexedReduction (baseDecoder decode) fallback
          (AdaptiveCtxReceive.wrapped decode (decisionClient c client)) index) +
      (qRaw : ℝ≥0∞) / (2 ^ 512 : Nat) := by
  rw [source_view, source_view, AdaptiveCtxSharedModes.real_view_eq, AdaptiveCtxSharedModes.replay_view_eq]
  apply AdaptiveCtxFullOutputPublicBounds.canonical_replay_advantage_bound decode c fallback
    (decisionClient c client) qHash qSeal qRaw
  · exact (isQueryBoundP_map_iff _ _ _).mpr (hash_bound c client qHash hashBound initialReduction)
  · exact (isQueryBoundP_map_iff _ _ _).mpr
      (target_bound c _ forward_seal_class client qSeal sealBound initialReduction)
  · exact (isQueryBoundP_map_iff _ _ _).mpr
      (target_bound c _ forward_raw_class client qRaw rawBound initialReduction)
  · exact small

/-- The selected privacy comparison reaches the ordinary-random endpoint for the same dynamic client. A global random-record world requires a further source simulation; it is not asserted here. -/
theorem selected_privacy (decode : RawDecoder) (c : Pqxdh.Crypto)
    (fallback : ModifiedNonceAeadForgery) (client : OracleComp Spec Bool)
    (qHash qSeal qRaw : Nat)
    (hashBound : client.IsQueryBoundP HashRoute qHash)
    (sealBound : client.IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : client.IsQueryBoundP (TargetClass IsRawQuery) qRaw)
    (small : qSeal < 2 ^ 96) :
    ENNReal.ofReal ((Prod.fst <$> sourceGame true decode c client).boolDistance
      (AdaptiveCtxPrivacyGuard.randomView decode (decisionClient c client))) ≤
      ENNReal.ofReal (modifiedNonceAeadINDDollarAdvantage c
        (AdaptiveCtxFullOutputValidation.validationReduction decode c (decisionClient c client) qHash)) +
      (qHash : ℝ≥0∞) * (((2 ^ 384 : Nat) : ℝ≥0∞))⁻¹ +
      2 * ∑ index ∈ Finset.range qRaw, modifiedNonceAeadINTCTXTAdvantage c
        (AdaptiveRawNonceAead.indexedReduction (baseDecoder decode) fallback
          (AdaptiveCtxReceive.wrapped decode (decisionClient c client)) index) +
      (qRaw : ℝ≥0∞) / (2 ^ 512 : Nat) +
      ENNReal.ofReal (modifiedNonceAeadINDDollarAdvantage c
        (AdaptiveCtxPrivacyGuard.viewReduction decode (decisionClient c client))) := by
  rw [source_view, AdaptiveCtxSharedModes.real_view_eq]
  apply AdaptiveCtxFullOutputPublicBounds.canonical_random_advantage_bound decode c fallback
    (decisionClient c client) qHash qSeal qRaw
  · exact (isQueryBoundP_map_iff _ _ _).mpr (hash_bound c client qHash hashBound initialReduction)
  · exact (isQueryBoundP_map_iff _ _ _).mpr
      (target_bound c _ forward_seal_class client qSeal sealBound initialReduction)
  · exact (isQueryBoundP_map_iff _ _ _).mpr
      (target_bound c _ forward_raw_class client qRaw rawBound initialReduction)
  · exact small

/-- The same selected record client pays the actual new reduction's query, byte, and challenger-internal sampling bills. -/
theorem selected_validation_bills (decode : RawDecoder) (c : Pqxdh.Crypto)
    (client : OracleComp Spec Bool) (qUniform qPrivate qHash qSeal qRaw qBytes : Nat)
    (uniformBound : client.IsQueryBoundP UniformRoute qUniform)
    (privateBound : client.IsQueryBoundP PrivateRoute qPrivate)
    (hashBound : client.IsQueryBoundP HashRoute qHash)
    (sealBound : client.IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : client.IsQueryBoundP (TargetClass IsRawQuery) qRaw)
    (bytesBound : PqxdhRecordLiftCtxModeBounds.PlaintextBound client qBytes) :
    (AdaptiveCtxFullOutputValidation.validationReduction decode c (decisionClient c client) qHash).main.IsQueryBoundP
      AdaptiveRawNonceAead.IsPrimitiveUniformQuery (qUniform + 64 * qPrivate + 64 * (qHash + qSeal + qRaw)) ∧
    (AdaptiveCtxFullOutputValidation.validationReduction decode c (decisionClient c client) qHash).main.IsQueryBoundP
      IsModifiedNonceAeadSealQuery (qSeal + 1) ∧
    NonceAeadRandomQueryBounds.PlaintextBound
      (AdaptiveCtxFullOutputValidation.validationReduction decode c (decisionClient c client) qHash).main (qBytes + 32) ∧
    (modifiedNonceAeadINDDollarRealExp c
      (AdaptiveCtxFullOutputValidation.validationReduction decode c (decisionClient c client) qHash)).IsTotalQueryBound
      (32 + (qUniform + 64 * qPrivate + 64 * (qHash + qSeal + qRaw))) ∧
    (modifiedNonceAeadINDDollarRandomExp
      (AdaptiveCtxFullOutputValidation.validationReduction decode c (decisionClient c client) qHash)).IsTotalQueryBound
      (qUniform + 64 * qPrivate + 64 * (qHash + qSeal + qRaw) + (qBytes + 32) + 16 * (qSeal + 1)) := by
  have bounds := decision_budgets c client qUniform qPrivate qHash qSeal qRaw
    uniformBound privateBound hashBound sealBound rawBound
  have bytes := decision_plaintext_bound c client qBytes bytesBound
  exact ⟨AdaptiveCtxFullOutputValidation.validationReduction_uniform_bound decode c (decisionClient c client)
      (qUniform + 64 * qPrivate) qHash qSeal qRaw bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2,
    AdaptiveCtxFullOutputValidation.validationReduction_seal_bound decode c (decisionClient c client)
      qHash qSeal bounds.2.2.1,
    AdaptiveCtxFullOutputQueryBounds.validationReduction_plaintext_bound decode c (decisionClient c client) qHash qBytes bytes,
    AdaptiveCtxFullOutputValidation.validationReal_uniform_bound decode c (decisionClient c client)
      (qUniform + 64 * qPrivate) qHash qSeal qRaw bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2,
    AdaptiveCtxFullOutputQueryBounds.validationRandom_uniform_bound decode c (decisionClient c client)
      (qUniform + 64 * qPrivate) qHash qSeal qRaw qBytes bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2 bytes⟩

end BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputCtxBounds

/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputCtxBounds.selected_integrity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputCtxBounds.selected_integrity

/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputCtxBounds.selected_privacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputCtxBounds.selected_privacy

/-- info: 'BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputCtxBounds.selected_validation_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputCtxBounds.selected_validation_bills
