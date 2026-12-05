-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenControl
/-! The actual repeated pin and mandatory Init authentication retain all refusal and failure paths before the same hidden one-use Server capability is accepted. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpen
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State handler)
open RegistrationServerReferenceCompiler (Environment)
open RegistrationNativeSecretWordMessage (ServerState)
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I}
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (marked : Bool)
local notation "wordImpl" => (fun query => (StateT.lift ((handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ RegistrationNativeSecretWordInterface.liftLocal marked) query) : StateT P (StateT (State n KemSK) ProbComp) _))
local notation "nativeImpl" => (fun query => (StateT.lift (((handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ RegistrationNativeSecretWordCheckedFrontend.realization candidate) ∘ₛ RegistrationNativePublicFrontend.liftLocal marked) query) : StateT P (StateT (State n KemSK) ProbComp) _))
attribute [local irreducible] RegistrationNativePlatformServerOpenControl.afterAuthentication
  RegistrationNativePlatformSecretWordOpen.afterAuthentication RegistrationAuthenticationCompiler.program
/-- Mandatory authentication uses the same actual effects and retains every failure or refusal before the identical one-use capability controller. -/
theorem after_pin (checks : Checks) (reserve : StateT P (StateT (State n KemSK) ProbComp) Bool)
    (verify : MldsaTranscriptAuth.Verify) (packet : registration.InitPacket)
    (current : RegistrationNativeServerPinRecompute.PinReply) (before : ServerState) (env : Environment) :
    (((RegistrationNativePlatformServerOpenControl.afterPin nativeImpl reserve setup checks verify packet current).run
      (before.eval candidate)).run env) =
      (fun result => ((result.1.1, result.1.2.eval candidate), result.2)) <$>
        (((RegistrationNativePlatformSecretWordOpen.afterPin wordImpl reserve setup checks verify packet current).run before).run env) := by
  unfold RegistrationNativePlatformServerOpenControl.afterPin RegistrationNativePlatformSecretWordOpen.afterPin
  cases current with
  | fail error | div => simp only [StateT.run_pure, LawfulApplicative.map_pure]
  | ok selectedPin =>
    cases selectedPin with
    | none => simp only [StateT.run_pure, LawfulApplicative.map_pure]
    | some pin =>
      simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenControl.effects_source
        setup wire route sign seed scalar candidate selected pairs publicKey challenge marked]
      refine bind_congr (fun checked => ?_)
      cases checked with
      | fail error | div => simp only [StateT.run_pure, LawfulApplicative.map_pure]
      | ok pair =>
        rcases pair with ⟨events, authenticated⟩
        cases authenticated
        all_goals first
          | exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenControl.after_authentication
              setup wire route sign seed scalar candidate selected pairs publicKey challenge marked checks reserve packet _ before env
          | simp only [StateT.run_pure, LawfulApplicative.map_pure]
attribute [local irreducible] RegistrationNativePlatformServerOpenControl.afterPin
  RegistrationNativePlatformSecretWordOpen.afterPin
/-- The actual corrected Accept with repeated pin hashing and effectful shared-platform reserve keeps its full hidden execution and one-use token after symbolic reference evaluation. -/
theorem accept_source (checks : Checks) (reserve : StateT P (StateT (State n KemSK) ProbComp) Bool)
    (verify : MldsaTranscriptAuth.Verify) (packet : registration.InitPacket) (before : ServerState) (env : Environment) :
    (((RegistrationNativePlatformServerOpenControl.accept nativeImpl reserve setup checks verify packet).run
      (before.eval candidate)).run env) =
      (fun result => ((result.1.1, result.1.2.eval candidate), result.2)) <$>
        (((RegistrationNativePlatformSecretWordOpen.accept wordImpl reserve setup checks verify packet).run before).run env) := by
  simp only [RegistrationNativePlatformServerOpenControl.accept, RegistrationNativePlatformSecretWordOpen.accept,
    StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
  simp only [show (before.eval candidate).pin = before.pin from rfl]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenControl.effects_source
    setup wire route sign seed scalar candidate selected pairs publicKey challenge marked]
  refine bind_congr (fun current => ?_)
  exact after_pin setup wire route sign seed scalar candidate selected pairs publicKey challenge marked checks reserve verify packet current before env
#guard_full_output_values after_pin includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenControl.effects_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenControl.after_authentication]
#guard_full_output_values accept_source includes [after_pin, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenControl.effects_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpen.after_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpen.after_pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpen.accept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpen.accept_source
