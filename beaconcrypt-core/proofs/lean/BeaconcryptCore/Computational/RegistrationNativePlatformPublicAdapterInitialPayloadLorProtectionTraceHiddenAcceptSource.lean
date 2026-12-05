-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordFrontend
/-! The actual corrected public Accept retains its complete persistent platform and hidden backend after symbolic one-use reference evaluation. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAcceptSource
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State handler)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView
open RegistrationServerReferenceCompiler (Environment)
open RegistrationNativeSecretWordMessage (ServerState)
variable {n : Nat} {I KemSK Platform : Type} {base : OracleSpec I}
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
attribute [local irreducible] RegistrationNativePlatformServerOpenControl.accept
  RegistrationNativePlatformSecretWordOpen.accept
/-- The actual corrected accept kernel shares the same platform reservation, root preparation and full hidden backend through symbolic evaluation. -/
theorem kernel (checks : Checks) (marked : Bool) (reserve : StateT Platform ProbComp Bool)
    (verify : MldsaTranscriptAuth.Verify) (packet : registration.InitPacket) (before : ServerState) (env : Environment) :
    nativeBase (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge
      (((RegistrationNativePlatformServerOpenControl.accept
        (RegistrationNativePlatformPublicFrontend.localHandler marked)
        (RegistrationNativePlatformPublicFrontend.platform reserve) setup checks verify packet).run (before.eval candidate)).run env) =
    (fun result => ((result.1.1, result.1.2.eval candidate), result.2)) <$>
      wordBase (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge
        (((RegistrationNativePlatformSecretWordOpen.accept
          (RegistrationNativePlatformSecretWordFrontendView.wordLocal marked)
          (RegistrationNativePlatformSecretWordOrdinary.platform reserve) setup checks verify packet).run before).run env) := by
  have nativeMap := RegistrationNativePlatformSecretWordOpenMap.native_accept
    (hom := native_hom (n := n) (Platform := Platform) setup wire route sign seed scalar candidate selected pairs publicKey challenge)
    (nativeImplementation := RegistrationNativePlatformPublicFrontend.localHandler marked)
    (reserve := RegistrationNativePlatformPublicFrontend.platform reserve) (setup := setup) (checks := checks)
    (verify := verify) (packet := packet) (before := before.eval candidate) (env := env)
  have wordMap := RegistrationNativePlatformSecretWordOpenMap.accept
    (hom := word_hom (n := n) (Platform := Platform) setup wire route sign seed scalar candidate selected pairs publicKey challenge)
    (implementation := RegistrationNativePlatformSecretWordFrontendView.wordLocal marked)
    (reserve := RegistrationNativePlatformSecretWordOrdinary.platform reserve) (setup := setup) (checks := checks)
    (verify := verify) (packet := packet) (before := before) (env := env)
  simp only [native_local, platform] at nativeMap
  simp only [word_local] at wordMap
  have sourceEq := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpen.accept_source
    setup wire route sign seed scalar candidate selected pairs publicKey challenge marked checks
    (wordBase (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge
      (RegistrationNativePlatformSecretWordOrdinary.platform reserve)) verify packet before env
  rw [← wordMap] at sourceEq
  exact nativeMap.trans sourceEq
#guard_full_output_values kernel includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpen.accept_source, RegistrationNativePlatformSecretWordOpenMap.native_accept, RegistrationNativePlatformSecretWordOpenMap.accept]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAcceptSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAcceptSource.kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAcceptSource.kernel
