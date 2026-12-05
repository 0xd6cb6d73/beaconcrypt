-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation
/-! Negative controls for actual nonce-rejecting challengers. Even a genuine key candidate cannot validate an already used nonce, and both challengers retain their reached state. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.CtxNonceAeadFullOutputNonceControls
open CtxRomAuth CtxNonceAeadIntCtxt CtxNonceAeadIndDollar CtxNonceAeadFullOutputValidation

/-- Reusing a nonce rejects the real validation decision and preserves the entire challenger state. -/
theorem real_reused_rejects (crypto : Pqxdh.Crypto) (key : CtxKey) (nonce : CtxNonce) {qHash : Nat}
    (probes : CtxKeyProbes qHash) (before : ModifiedNonceAeadHandlerState) (used : nonce ∈ before.usedNonces) :
    (fun result => (validationAccept crypto nonce probes result.1, result.2)) <$>
      (modifiedNonceAeadSealOracle crypto key (validationInput nonce)).run before = pure (false, before) := by
  simp only [modifiedNonceAeadSealOracle_run, validationInput_nonce, used, ite_true, map_pure,
    validationAccept, candidatesAccept]

/-- Reusing a nonce rejects the random validation decision without drawing body/tag bytes or changing its reached state. -/
theorem random_reused_rejects (crypto : Pqxdh.Crypto) (nonce : CtxNonce) {qHash : Nat}
    (probes : CtxKeyProbes qHash) (before : ModifiedNonceAeadHandlerState) (used : nonce ∈ before.usedNonces) :
    (fun result => (validationAccept crypto nonce probes result.1, result.2)) <$>
      (modifiedNonceAeadINDDollarRandomSealOracle (validationInput nonce)).run before = pure (false, before) := by
  simp only [modifiedNonceAeadINDDollarRandomSealOracle, StateT.run, validationInput_nonce, used, ite_true,
    map_pure, validationAccept, candidatesAccept]
end BeaconcryptCore.Computational.CtxNonceAeadFullOutputNonceControls
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputNonceControls.real_reused_rejects' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputNonceControls.real_reused_rejects
/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputNonceControls.random_reused_rejects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputNonceControls.random_reused_rejects
