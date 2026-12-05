-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsAnnotationHash
/-! Pure archival capture and ordinal annotation preserve each actual low callback hash count. Lowering the native environment command then retains every admission failure and uses the original conservative ledger hash cells. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
variable {n : Nat} {I E KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- The original conservative ledger hash cell for each public class, derived here as an upper allowance for the actual source leaves. -/
def LedgerHash : Fin 14 → Nat := ![0, 1, 4, 4, 20, 4, 0, 1, 0, 0, 0, 0, 0, 0]

/-- Actual native environment lowering preserves each original ledger hash cell, including every oversized operand refusal. -/
theorem step_hash (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (query : RegistrationNativeEntropyInterface.EnvQuery) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA (n := n) setup checks representation
      writer credential view failure allocation reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared query)
      (LedgerHash (RegistrationNativeInterface.queryClass (.inl (.inr query.val)))) := by
  intro before
  rcases query with ⟨command, permitted⟩
  cases command with
  | create edPin mlPin keyId =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA,
      RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
    split
    · split
      · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
        apply (annotated_hash setup checks representation writer credential view failure allocation reserveRegistration reservePeer
          erased helper hidden selectedAccept selected prepared _ before).mono
        change 0 ≤ 1
        decide
      · simp only [simulateQ_pure, StateT.run_pure]; trivial
    · simp only [simulateQ_pure, StateT.run_pure]; trivial
  | bundle owner =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA,
      RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
    apply (annotated_hash setup checks representation writer credential view failure allocation reserveRegistration reservePeer
      erased helper hidden selectedAccept selected prepared _ before).mono
    change 1 ≤ 4
    decide
  | accept raw =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA,
      RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
    split
    · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
      apply (annotated_hash setup checks representation writer credential view failure allocation reserveRegistration reservePeer
        erased helper hidden selectedAccept selected prepared _ before).mono
      change 1 ≤ 4
      decide
    · simp only [simulateQ_pure, StateT.run_pure]; trivial
  | build handle payload =>
    cases payload with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA,
        RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
      apply (annotated_hash setup checks representation writer credential view failure allocation reserveRegistration reservePeer
        erased helper hidden selectedAccept selected prepared _ before).mono
      change 5 ≤ 20
      decide
    | some bytes =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA,
        RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
      split
      · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
        apply (annotated_hash setup checks representation writer credential view failure allocation reserveRegistration reservePeer
          erased helper hidden selectedAccept selected prepared _ before).mono
        change 5 ≤ 20
        decide
      · simp only [simulateQ_pure, StateT.run_pure]; trivial
  | finish owner raw =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA,
      RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
    split
    · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
      apply (annotated_hash setup checks representation writer credential view failure allocation reserveRegistration reservePeer
        erased helper hidden selectedAccept selected prepared _ before).mono
      change 3 ≤ 4
      decide
    · simp only [simulateQ_pure, StateT.run_pure]; trivial
  | hmac key message =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.stepA,
      RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query]
    exact annotated_hash setup checks representation writer credential view failure allocation reserveRegistration reservePeer
      erased helper hidden selectedAccept selected prepared _ before
  | hash bytes => exact False.elim permitted
  | serverSend keyId bytes => exact False.elim permitted
  | serverRaw raw => exact False.elim permitted
  | beaconSend owner bytes => exact False.elim permitted
  | beaconRaw owner raw => exact False.elim permitted

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.LedgerHash' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.LedgerHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.step_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.step_hash
