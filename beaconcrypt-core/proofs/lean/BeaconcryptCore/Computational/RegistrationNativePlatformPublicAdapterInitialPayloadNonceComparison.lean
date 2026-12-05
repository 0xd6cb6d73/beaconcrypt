-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad
/-! Actual checked/unfiltered source nonce handlers satisfy the fundamental lemma internally. Every adaptive continuation and terminal failure/default-guess observer is retained. The sole remaining source term is the genuine unfiltered nonce-event probability. -/
open CoreModels OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceComparison
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource
variable {A : Type}
variable (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)

private theorem agreement : RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.Agreement
    (checked decode crypto key) (unfiltered decode crypto key) :=
  fun query before _good => masked_query decode crypto key query before

/-- Every actual adaptive selected-key source program has the same complete masked distribution under the checked and unfiltered source handlers. -/
theorem program_masked (work : OracleComp Spec A) (before : State) :
    mask <$> (simulateQ (checked decode crypto key) work).run before =ᵈ
      mask <$> (simulateQ (unfiltered decode crypto key) work).run before :=
  RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.program_masked _ _ (agreement decode crypto key)
    (checked_bad decode crypto key) (unfiltered_bad decode crypto key) work before

/-- Checked nonce stopping and genuine repeated native sealing have the same unconditioned probability on the actual complete adaptive client. -/
theorem bad_probability (work : OracleComp Spec A) (before : State) :
    Pr{let result ← (simulateQ (checked decode crypto key) work).run before}[result.2.2 = true] =
      Pr{let result ← (simulateQ (unfiltered decode crypto key) work).run before}[result.2.2 = true] :=
  RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.program_bad _ _ (agreement decode crypto key)
    (checked_bad decode crypto key) (unfiltered_bad decode crypto key) work before

/-- Any actual terminal decision, including source failure/default guessing and eligibility, differs by at most one genuine unfiltered source nonce-event mass. No freshness or whole-program equality premise is supplied. -/
theorem decision_gap (work : OracleComp Spec A) (before : State) (observe : A × State → ProbComp Bool) :
    ENNReal.absDiff
      (Pr{let decision ← ((simulateQ (unfiltered decode crypto key) work).run before >>= observe)}[decision = true])
      (Pr{let decision ← ((simulateQ (checked decode crypto key) work).run before >>= observe)}[decision = true]) ≤
      Pr{let result ← (simulateQ (unfiltered decode crypto key) work).run before}[result.2.2 = true] := by
  have reversed : RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.Agreement
      (unfiltered decode crypto key) (checked decode crypto key) :=
    fun query current _good => (masked_query decode crypto key query current).symm
  exact RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.decision_gap _ _ reversed
    (unfiltered_bad decode crypto key) (checked_bad decode crypto key) work before observe

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceComparison

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceComparison.program_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceComparison.program_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceComparison.bad_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceComparison.bad_probability

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceComparison.decision_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadNonceComparison.decision_gap
