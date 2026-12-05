import BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidation

set_option warningAsError true

/-! Executable controls for the full-output candidate comparison. These synthetic ciphertexts test the decision, independently of any primitive security assumption. -/
open OracleComp OracleSpec ENNReal
namespace BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidationControls
open CtxRomAuth CtxNonceAeadIntCtxt CtxNonceAeadFullOutputValidation

private def zeroCiphertext : ModifiedNonceAeadCiphertext :=
  ⟨List.replicate 32 0, List.replicate 16 0, rfl⟩
private def differentBody : ModifiedNonceAeadCiphertext :=
  ⟨1 :: List.replicate 31 0, List.replicate 16 0, rfl⟩
private def wrongLength : ModifiedNonceAeadCiphertext :=
  ⟨List.replicate 31 0, List.replicate 16 0, rfl⟩
private def singleton : List.Vector (Option ModifiedNonceAeadCiphertext) 1 :=
  ⟨[some zeroCiphertext], rfl⟩
private def repeated : List.Vector (Option ModifiedNonceAeadCiphertext) 2 :=
  ⟨[some zeroCiphertext, some zeroCiphertext], rfl⟩
private def empty : List.Vector (Option ModifiedNonceAeadCiphertext) 0 := ⟨[], rfl⟩

-- Correct complete response accepts; absent response and empty candidates reject.
#guard candidatesAccept singleton (some zeroCiphertext)
#guard !(candidatesAccept singleton none)
#guard !(candidatesAccept empty (some zeroCiphertext))
-- A repeated candidate is harmless to the list-size union bound.
#guard candidatesAccept repeated (some zeroCiphertext)
-- A matching tag with different body must fail the new decision.
#guard zeroCiphertext.tag == differentBody.tag
#guard !(candidatesAccept singleton (some differentBody))
-- A short body is rejected even when the detached tag matches.
#guard zeroCiphertext.tag == wrongLength.tag
#guard !(candidatesAccept singleton (some wrongLength))

/-- The tag-only control retains its original 128-bit false-match allowance. -/
theorem tagOnly_false_match_allowance {count : ℕ}
    (candidates : List.Vector (Option (FixedBytes 16)) count) :
    Pr{let tag ← $ᵗ (FixedBytes 16)}[CtxNonceAeadIndDollarValidation.CtxValidationTagHit tag candidates] ≤
      (count : ENNReal) * (((2 ^ 128 : ℕ) : ENNReal))⁻¹ := by
  simpa only [CtxNonceAeadIndDollarValidation.ctxValidationTag_card] using
    CtxNonceAeadIndDollarValidation.probEvent_uniformValidationTag_hit_le candidates

end BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidationControls

/-- info: 'BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidationControls.tagOnly_false_match_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.CtxNonceAeadFullOutputValidationControls.tagOnly_false_match_allowance
