-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownBounds
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputPublicBounds
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Generic full-output ciphertext privacy for every client of the dynamic known-key CTX interface. The client is an arbitrary adaptive computation that may generate known keys after earlier replies and that issues selected-key queries to the one CTX challenger. Its real source decision, run on the actual dynamic known-key source game with the real challenger, is compared with the ordinary random replay view of the constructed one-key client. The loss is the five-term full-output bound: the full body-plus-tag validation IND$ advantage, the 384-bit hash collision term over the counted shared hashes, twice the sum of the attempt-indexed INT-CTXT forgery advantages over the counted raw receive attempts, the 512-bit raw guessing term, and the replay-view IND$ advantage. No hypothesis about the whole execution is assumed: the only premises are the client's own hash, selected-seal and selected-raw query budgets and the 2^96 nonce-counter bound. The module also states the actual uniform, seal, plaintext and total query bills of the validation reduction. It is the client-generic sibling of the initial-payload provider instance and does not depend on any initial-payload or disclosure module. -/
open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownKeys AdaptiveCtxDynamicKnownBounds
open CtxNonceAeadIntCtxt CtxNonceAeadIndDollarValidation

/-- The five-term full-output CTX privacy loss of a dynamic known-key client, charged on the constructed ordinary one-key client with `qHash` shared hashes and `qRaw` raw receive attempts. -/
noncomputable def loss (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto)
    (fallback : ModifiedNonceAeadForgery) (client : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool)
    (qHash qRaw : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (modifiedNonceAeadINDDollarAdvantage crypto
      (AdaptiveCtxFullOutputValidation.validationReduction decode crypto (decisionClient crypto client) qHash)) +
    (qHash : ℝ≥0∞) * (((2 ^ 384 : Nat) : ℝ≥0∞))⁻¹ +
    2 * ∑ index ∈ Finset.range qRaw, modifiedNonceAeadINTCTXTAdvantage crypto
      (AdaptiveRawNonceAead.indexedReduction (baseDecoder decode) fallback
        (AdaptiveCtxReceive.wrapped decode (decisionClient crypto client)) index) +
    (qRaw : ℝ≥0∞) / (2 ^ 512 : Nat) +
    ENNReal.ofReal (modifiedNonceAeadINDDollarAdvantage crypto
      (AdaptiveCtxPrivacyGuard.viewReduction decode (decisionClient crypto client)))

/-- Every dynamic known-key client's real source decision is close to the ordinary random replay view of its constructed one-key client, with full body-plus-tag validation and every attempt-indexed forgery reduction. The only premises are the client's own query budgets and the nonce-counter bound. -/
theorem privacy (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto)
    (fallback : ModifiedNonceAeadForgery) (client : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool)
    (qHash qSeal qRaw : Nat)
    (hashBound : client.IsQueryBoundP HashRoute qHash)
    (sealBound : client.IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : client.IsQueryBoundP (TargetClass IsRawQuery) qRaw)
    (small : qSeal < 2 ^ 96) :
    ENNReal.ofReal ((Prod.fst <$> AdaptiveCtxDynamicKnownKeys.sourceGame true decode crypto client).boolDistance
      (AdaptiveCtxPrivacyGuard.randomView decode (decisionClient crypto client))) ≤
      loss decode crypto fallback client qHash qRaw := by
  rw [source_view, AdaptiveCtxSharedModes.real_view_eq]
  apply AdaptiveCtxFullOutputPublicBounds.canonical_random_advantage_bound decode crypto fallback
    (decisionClient crypto client) qHash qSeal qRaw
  · exact (isQueryBoundP_map_iff _ _ _).mpr (hash_bound crypto _ qHash hashBound initialReduction)
  · exact (isQueryBoundP_map_iff _ _ _).mpr
      (target_bound crypto _ AdaptiveCtxSharedTarget.forward_seal_class _ qSeal sealBound initialReduction)
  · exact (isQueryBoundP_map_iff _ _ _).mpr
      (target_bound crypto _ AdaptiveCtxSharedTarget.forward_raw_class _ qRaw rawBound initialReduction)
  · exact small

/-- The same comparison without the nonce-counter premise: the bound is the full-output loss when fewer than 2^96 selected seals are allowed and is trivial otherwise. -/
theorem privacy_le_ite (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto)
    (fallback : ModifiedNonceAeadForgery) (client : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool)
    (qHash qSeal qRaw : Nat)
    (hashBound : client.IsQueryBoundP HashRoute qHash)
    (sealBound : client.IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : client.IsQueryBoundP (TargetClass IsRawQuery) qRaw) :
    ENNReal.ofReal ((Prod.fst <$> AdaptiveCtxDynamicKnownKeys.sourceGame true decode crypto client).boolDistance
      (AdaptiveCtxPrivacyGuard.randomView decode (decisionClient crypto client))) ≤
      if qSeal < 2 ^ 96 then loss decode crypto fallback client qHash qRaw else ⊤ := by
  split_ifs with small
  · exact privacy decode crypto fallback client qHash qSeal qRaw hashBound sealBound rawBound small
  · exact le_top

/-- The validation reduction of any dynamic known-key client has one extra seal, 32 extra plaintext bytes and the exact source/challenger uniform counts. Known-key local work forwards its actual hash queries to the same challenger. -/
theorem validation_bills (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto)
    (client : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool)
    (qUniform qHash qSeal qRaw qBytes : Nat)
    (uniformBound : client.IsQueryBoundP UniformRoute qUniform)
    (hashBound : client.IsQueryBoundP HashRoute qHash)
    (sealBound : client.IsQueryBoundP (TargetClass SourceSeal) qSeal)
    (rawBound : client.IsQueryBoundP (TargetClass IsRawQuery) qRaw)
    (bytesBound : PlaintextBound client qBytes) :
    (AdaptiveCtxFullOutputValidation.validationReduction decode crypto
      (decisionClient crypto client) qHash).main.IsQueryBoundP
        AdaptiveRawNonceAead.IsPrimitiveUniformQuery (qUniform + 64 * (qHash + qSeal + qRaw)) ∧
    (AdaptiveCtxFullOutputValidation.validationReduction decode crypto
      (decisionClient crypto client) qHash).main.IsQueryBoundP
        IsModifiedNonceAeadSealQuery (qSeal + 1) ∧
    NonceAeadRandomQueryBounds.PlaintextBound
      (AdaptiveCtxFullOutputValidation.validationReduction decode crypto
        (decisionClient crypto client) qHash).main (qBytes + 32) ∧
    (modifiedNonceAeadINDDollarRealExp crypto
      (AdaptiveCtxFullOutputValidation.validationReduction decode crypto
        (decisionClient crypto client) qHash)).IsTotalQueryBound
      (32 + (qUniform + 64 * (qHash + qSeal + qRaw))) ∧
    (modifiedNonceAeadINDDollarRandomExp
      (AdaptiveCtxFullOutputValidation.validationReduction decode crypto
        (decisionClient crypto client) qHash)).IsTotalQueryBound
      (qUniform + 64 * (qHash + qSeal + qRaw) + (qBytes + 32) + 16 * (qSeal + 1)) := by
  let ordinary := decisionClient crypto client
  have bounds := decision_budgets crypto client qUniform qHash qSeal qRaw uniformBound hashBound sealBound rawBound
  have bytes := decision_plaintext_bound crypto client qBytes bytesBound
  exact ⟨AdaptiveCtxFullOutputValidation.validationReduction_uniform_bound _ crypto ordinary
      qUniform qHash qSeal qRaw bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2,
    AdaptiveCtxFullOutputValidation.validationReduction_seal_bound _ crypto ordinary qHash qSeal bounds.2.2.1,
    AdaptiveCtxFullOutputQueryBounds.validationReduction_plaintext_bound _ crypto ordinary qHash qBytes bytes,
    AdaptiveCtxFullOutputValidation.validationReal_uniform_bound _ crypto ordinary
      qUniform qHash qSeal qRaw bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2,
    AdaptiveCtxFullOutputQueryBounds.validationRandom_uniform_bound _ crypto ordinary
      qUniform qHash qSeal qRaw qBytes bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2 bytes⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy

namespace BeaconcryptCore.Computational

#guard_full_output_values RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.privacy includes [
  AdaptiveCtxFullOutputValidation.validationReduction,
  AdaptiveCtxFullOutputPublicBounds.canonical_random_advantage_bound,
  AdaptiveCtxDynamicKnownKeys.source_view]

#guard_full_output_values RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.privacy excludes [
  AdaptiveCtxPrefixValidation.validationReduction]

#guard_full_output_values RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.privacy_le_ite includes [
  AdaptiveCtxFullOutputValidation.validationReduction]

#guard_full_output_values RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.privacy_le_ite excludes [
  AdaptiveCtxPrefixValidation.validationReduction]

#guard_full_output_values RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.validation_bills includes [
  AdaptiveCtxFullOutputValidation.validationReduction_uniform_bound,
  AdaptiveCtxFullOutputQueryBounds.validationReduction_plaintext_bound,
  AdaptiveCtxFullOutputQueryBounds.validationRandom_uniform_bound]

end BeaconcryptCore.Computational

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.loss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.privacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.privacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.privacy_le_ite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.privacy_le_ite

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.validation_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.validation_bills
