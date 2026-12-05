-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView
/-! Free local callback programs preserve their actual shared platform and hidden backend under the literal native and symbolic envelope embeddings. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendPrograms
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State handler)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView
variable {n : Nat} {I KemSK Platform A : Type} {base : OracleSpec I}
private theorem lift_program {J : Type} {spec : OracleSpec J} {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl spec m) (work : OracleComp spec A) :
    simulateQ (fun query => (StateT.lift (implementation query) : StateT Platform m _)) work =
      StateT.lift (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value =>
    funext previous
    simp only [simulateQ_pure, StateT.monad_pure_def, StateT.pure, StateT.lift, pure_bind]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    funext previous
    simp only [StateT.monad_bind_def, StateT.bind, StateT.lift, bind_assoc, pure_bind]
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
/-- Every actual native free local program preserves its full actual hidden execution and common platform. -/
theorem native_program (marked : Bool) (work : OracleComp (RegistrationBeaconReferenceCompiler.Spec n KemSK) A) :
    nativeBase setup wire route sign seed scalar candidate selected pairs publicKey challenge
      (simulateQ (RegistrationNativePlatformPublicFrontend.localHandler marked) work) =
    (StateT.lift (simulateQ ((handler setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
      RegistrationNativeSecretWordCheckedFrontend.realization candidate) ∘ₛ RegistrationNativePublicFrontend.liftLocal marked) work) :
      StateT Platform (StateT (State n KemSK) ProbComp) A) := by
  unfold nativeBase
  rw [RegistrationNativePlatformInterpret.state_simulate]
  change simulateQ (fun query => nativeBase setup wire route sign seed scalar candidate selected pairs publicKey challenge
    (RegistrationNativePlatformPublicFrontend.localHandler marked query)) work = _
  simp only [native_local]
  rw [lift_program]
/-- Every actual symbolic free local program preserves that same full hidden execution and platform. -/
theorem word_program (marked : Bool) (work : OracleComp (RegistrationNativeSecretWordInterface.LocalSpec n KemSK) A) :
    wordBase setup wire route sign seed scalar candidate selected pairs publicKey challenge
      (simulateQ (RegistrationNativePlatformSecretWordFrontendView.wordLocal marked) work) =
    (StateT.lift (simulateQ (handler setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
      RegistrationNativeSecretWordInterface.liftLocal marked) work) : StateT Platform (StateT (State n KemSK) ProbComp) A) := by
  unfold wordBase
  rw [RegistrationNativePlatformInterpret.state_simulate]
  change simulateQ (fun query => wordBase setup wire route sign seed scalar candidate selected pairs publicKey challenge
    (RegistrationNativePlatformSecretWordFrontendView.wordLocal marked query)) work = _
  simp only [word_local, lift_program]
#guard_full_output_values native_program includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.native_local, RegistrationNativePlatformInterpret.state_simulate, lift_program]
#guard_full_output_values word_program includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.word_local, RegistrationNativePlatformInterpret.state_simulate, lift_program]
#guard_full_output_values native_program excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values word_program excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendPrograms

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendPrograms.native_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendPrograms.native_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendPrograms.word_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendPrograms.word_program
