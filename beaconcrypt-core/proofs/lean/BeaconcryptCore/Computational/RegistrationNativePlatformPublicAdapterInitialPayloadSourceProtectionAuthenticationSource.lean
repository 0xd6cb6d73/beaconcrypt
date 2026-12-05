-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeKemPublicTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformMldsaProgram
/-! The literal physical authentication callback retains the complete publicly verified tuple, including the prekey, through its actual platform-coin lifting. This parsing/source fact does not assert prekey origin or strengthen the broad eligibility event. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionAuthenticationSource
attribute [local irreducible] RegistrationWorldAuthentication.begin
variable {n : Nat} {I KemSK Reader Response P : Type} {base : OracleSpec I}

/-- Every actual successful physical authentication gives exactly the original public accepted identity, prekey, one-time and PQ tuple, independently of subsequent agreement or publication. -/
theorem accepted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before after : RegistrationServerFrontendCompiler.State n) (previous next : P)
    (events : List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (supported : ((.ok (events, .Accepted authenticated), after), next) ∈ support
      (((RegistrationNativePlatformSourceAccept.authenticate RegistrationNativePlatformMldsaProgram.coins
        setup codec route verify pin packet).run before).run previous)) :
    PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate packet) =
      some (RegistrationRootInput.identity authenticated.registration, RegistrationRootInput.keys authenticated.registration) := by
  rw [RegistrationNativePlatformSourceAccept.authenticate_run] at supported
  simp only [RegistrationNativePlatformMldsaProgram.lift_coins,
    StateT.run_map, StateT.run_lift, bind_pure_comp, Functor.map_map, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  have replyEq : actual.1 = .ok (events, .Accepted authenticated) := congrArg (fun value => value.1.1) same
  change (actual.1, actual.2) ∈ _ at called
  rw [replyEq] at called
  exact RegistrationNativeKemPublicTarget.world_accepted setup codec route verify pin packet
    before.world.world.1 actual.2 events authenticated called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionAuthenticationSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionAuthenticationSource.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionAuthenticationSource.accepted
