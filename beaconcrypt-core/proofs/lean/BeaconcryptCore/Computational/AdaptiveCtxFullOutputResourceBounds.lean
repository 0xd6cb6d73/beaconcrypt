-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputQueryBounds
/-! A named complete resource certificate for the concrete full-output validation adversary. Source coins, submitted bytes and the challenger's internal sampling remain distinct. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.AdaptiveCtxFullOutputResourceBounds
open AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveRawNonceAead
open CtxNonceAeadIntCtxt CtxNonceAeadIndDollar CtxNonceAeadIndDollarValidation

/-- The complete actual primitive adversary and both challengers have their declared source and internal resource bills. -/
def ValidationResources (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto)
    (client : OracleComp ReceiveSpec Bool) (qCoins qHash qSeal qRaw qBytes : Nat) : Prop :=
  let reduction := AdaptiveCtxFullOutputValidation.validationReduction decode crypto client qHash
  let Q := qCoins + 64 * (qHash + qSeal + qRaw)
  reduction.main.IsQueryBoundP IsPrimitiveUniformQuery Q ∧
  reduction.main.IsQueryBoundP IsModifiedNonceAeadSealQuery (qSeal + 1) ∧
  NonceAeadRandomQueryBounds.PlaintextBound reduction.main (qBytes + 32) ∧
  (modifiedNonceAeadINDDollarRealExp crypto reduction).IsTotalQueryBound (32 + Q) ∧
  (modifiedNonceAeadINDDollarRandomExp reduction).IsTotalQueryBound (Q + (qBytes + 32) + 16 * (qSeal + 1))

/-- The named certificate is constructed from the actual source categories and source plaintext bytes. -/
theorem validation_resources (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto)
    (client : OracleComp ReceiveSpec Bool) (qCoins qHash qSeal qRaw qBytes : Nat)
    (coins : client.IsQueryBoundP SourceUniform qCoins) (hash : client.IsQueryBoundP SourceHash qHash)
    (seals : client.IsQueryBoundP SourceSeal qSeal) (raw : client.IsQueryBoundP IsRawQuery qRaw)
    (bytes : AdaptiveCtxPlaintextQueryBounds.SourcePlaintextBound client qBytes) :
    ValidationResources decode crypto client qCoins qHash qSeal qRaw qBytes :=
  ⟨AdaptiveCtxFullOutputValidation.validationReduction_uniform_bound decode crypto client qCoins qHash qSeal qRaw coins hash seals raw,
    AdaptiveCtxFullOutputValidation.validationReduction_seal_bound decode crypto client qHash qSeal seals,
    AdaptiveCtxFullOutputQueryBounds.validationReduction_plaintext_bound decode crypto client qHash qBytes bytes,
    AdaptiveCtxFullOutputValidation.validationReal_uniform_bound decode crypto client qCoins qHash qSeal qRaw coins hash seals raw,
    AdaptiveCtxFullOutputQueryBounds.validationRandom_uniform_bound decode crypto client qCoins qHash qSeal qRaw qBytes coins hash seals raw bytes⟩
end BeaconcryptCore.Computational.AdaptiveCtxFullOutputResourceBounds
/-- info: 'BeaconcryptCore.Computational.AdaptiveCtxFullOutputResourceBounds.validation_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.AdaptiveCtxFullOutputResourceBounds.validation_resources
