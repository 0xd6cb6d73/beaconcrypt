-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputValidation

/-! Additive record-integrity loss for the concrete full-output validator. The old loss and its consumers remain available. This definition alone asserts no record-lift or public-adapter theorem. -/
open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputIdeal
open CtxRomAuth AdaptiveCtxReceive

noncomputable def integrityLoss (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) (client : OracleComp ReceiveSpec Bool)
    (qHash qRaw : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (CtxNonceAeadIndDollarValidation.modifiedNonceAeadINDDollarAdvantage crypto
    (AdaptiveCtxFullOutputValidation.validationReduction decode crypto client qHash)) +
  (qHash : ℝ≥0∞) * (((2 ^ 384 : Nat) : ℝ≥0∞))⁻¹ +
  2 * ∑ index ∈ Finset.range qRaw, CtxNonceAeadIntCtxt.modifiedNonceAeadINTCTXTAdvantage crypto
    (AdaptiveRawNonceAead.indexedReduction (baseDecoder decode) fallback (wrapped decode client) index) +
  (qRaw : ℝ≥0∞) / (2 ^ 512 : Nat)

end BeaconcryptCore.Computational.PqxdhRecordLiftFullOutputIdeal
