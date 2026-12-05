-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputValidation

/-! The one alias case of the live forward-secrecy proof that is not free: the material-key alias of the CTX hop.

In the CTX hop the material key of the tested cell is hidden behind the one-key CTX challenger, while the world-side event still requires that no read reply of the client equals that key. If the client offers each read reply as a key probe (a hash query whose public input starts with the candidate key), the hidden-key membership is the existing probe event `AdaptiveCtxFullOutputValidation.ProbeEvent` on the real logged CTX game of the constructed one-key client. Its probability is bounded in closed form by the IND$ advantage of the existing full-output validation reduction plus the 384-bit random-validation term per probe (`ctx_alias_bound`). The named term `ctxAliasLoss` carries this bound with the same finite one-unit fallback as `LiveFsCtxPrivacy.loss` outside the 2^96 nonce-counter allowance; it is finite (`ctxAliasLoss_ne_top`) and never exceeds the CTX privacy loss at the same probe count (`ctxAliasLoss_le_privacy`). The term belongs to `ctxLoss` of the CTX hop and to the record ledger. The only premise is the client's own selected-seal budget, already a premise of `LiveFsCtxPrivacy.privacy`. -/

open OracleComp OracleSpec
open scoped ENNReal
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownKeys AdaptiveCtxDynamicKnownBounds
open CtxNonceAeadIntCtxt CtxNonceAeadIndDollarValidation

/-- The CTX material-key alias term: the full-output validation IND$ advantage of the constructed one-key client with `qProbe` key probes plus the random-validation term, inside the nonce-counter allowance; one unit outside it. -/
noncomputable def ctxAliasLoss (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (client : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool) (qProbe qSeal : Nat) : ℝ≥0∞ :=
  if qSeal < 2 ^ 96 then
    ENNReal.ofReal (modifiedNonceAeadINDDollarAdvantage crypto
        (AdaptiveCtxFullOutputValidation.validationReduction decode crypto (decisionClient crypto client) qProbe)) +
      (qProbe : ℝ≥0∞) * (((2 ^ 384 : Nat) : ℝ≥0∞))⁻¹
  else 1

/-- The hidden CTX key is among the first `qProbe` probe candidates of the real logged one-key game with probability at most `ctxAliasLoss`. -/
theorem ctx_alias_bound (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (client : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool) (qProbe qSeal : Nat)
    (sealBound : client.IsQueryBoundP (TargetClass SourceSeal) qSeal) :
    Pr{let x ← AdaptiveCtxLogSimulation.retainedLoggedGame decode crypto (decisionClient crypto client)}[
      AdaptiveCtxFullOutputValidation.ProbeEvent qProbe x] ≤ ctxAliasLoss decode crypto client qProbe qSeal := by
  unfold ctxAliasLoss
  split
  · rename_i small
    have bounded : (decisionClient crypto client).IsQueryBoundP SourceSeal qSeal :=
      (isQueryBoundP_map_iff _ _ _).mpr
        (target_bound crypto _ AdaptiveCtxSharedTarget.forward_seal_class _ qSeal sealBound initialReduction)
    exact AdaptiveCtxFullOutputValidation.loggedProbe_le_indDollar decode crypto (decisionClient crypto client)
      qProbe qSeal bounded small
  · exact prEvent_le_one _

/-- The alias term is finite for every client and budget. -/
theorem ctxAliasLoss_ne_top (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (client : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool) (qProbe qSeal : Nat) :
    ctxAliasLoss decode crypto client qProbe qSeal ≠ ⊤ := by
  unfold ctxAliasLoss
  split
  · have nonzero : ((2 ^ 384 : Nat) : ℝ≥0∞) ≠ 0 := by
      rw [Nat.cast_pow]
      exact pow_ne_zero _ (by norm_num)
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr nonzero)⟩
  · simp

/-- At the same probe count the alias term is at most the CTX privacy loss: the CTX hop pays at most one more copy of its own loss for the material-key alias. -/
theorem ctxAliasLoss_le_privacy (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (fallback : ModifiedNonceAeadForgery) (client : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool)
    (qHash qSeal qRaw : Nat) :
    ctxAliasLoss decode crypto client qHash qSeal ≤
      RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss decode crypto fallback client qHash qSeal qRaw := by
  unfold ctxAliasLoss RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss
  split
  · unfold RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.loss
    calc _ ≤ _ + 2 * ∑ index ∈ Finset.range qRaw, modifiedNonceAeadINTCTXTAdvantage crypto
            (AdaptiveRawNonceAead.indexedReduction (baseDecoder decode) fallback
              (AdaptiveCtxReceive.wrapped decode (decisionClient crypto client)) index) := le_self_add
      _ ≤ _ + (qRaw : ℝ≥0∞) / (2 ^ 512 : Nat) := le_self_add
      _ ≤ _ := le_self_add
  · exact le_rfl

#guard_full_output_values ctx_alias_bound includes [AdaptiveCtxFullOutputValidation.loggedProbe_le_indDollar,
  AdaptiveCtxFullOutputValidation.validationReduction]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctx_alias_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctx_alias_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss_ne_top

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss_le_privacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss_le_privacy
