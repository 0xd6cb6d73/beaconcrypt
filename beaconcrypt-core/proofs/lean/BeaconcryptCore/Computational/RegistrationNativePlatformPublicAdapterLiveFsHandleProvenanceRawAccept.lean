-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceObservedAccept
/-! The actual public raw Accept parser retains the complete successful token receipt and reference from its typed continuation. Parser refusal and failed typed outcomes cannot fabricate a successful public token. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem resultOption_some {Value : Type} (value : RustM (Option Value)) (answer : Value)
    (returned : RegistrationNativeRawAdapter.resultOption value = some answer) : value = .ok (some answer) := by
  cases value <;> simp_all [RegistrationNativeRawAdapter.resultOption]

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (rootIndex parsed : Nat)

theorem low_accept_success (raw : Slice U8) (before : StateH n source P KemSK)
    (result : (Option Nat × List (Option Handle)) × StateH n source P KemSK) (token : Nat)
    (supported : result ∈ support ((lowH cfg rootIndex parsed (.inl (.inr (.accept raw)))).run before))
    (successful : result.1.1 = some token) : TokenReceipt ([], before) (result.1.2, result.2) token := by
  rw [low_accept_run cfg rootIndex parsed raw before] at supported
  split at supported
  · simp only [mem_support_pure_iff] at supported
    simp [supported] at successful
  · simp only [support_map] at supported
    obtain ⟨typed, first, rfl⟩ := supported
    exact accept_success cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge _ rootIndex cfg.reserveRegistration _ before typed token first
      (resultOption_some typed.1.1 token successful)


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_accept_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_accept_success
