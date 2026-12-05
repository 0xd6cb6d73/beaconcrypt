-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceSimulation
import BeaconcryptCore.Computational.RegistrationAuthenticationHashBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformMldsaProgram
/-! Current Init authentication retains its actual shared hash, verification, failures and complete native state. Only its one possible transcript hash can sample. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication
open PqxdhServerAuthExperiment (Setup Codec)
variable {n : Nat} {I KemSK Reader Response Value : Type} {base : OracleSpec I}
attribute [local irreducible] RegistrationAuthenticationExecutor.begin registration.begin_init_authentication
/-- The actual native verifier leaves local signature checks pure and retains the shared64-byte transcript hash sampler. -/
theorem callback_draws (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) (before : PqxdhRecordLiftWorld.State n) :
    ((RegistrationWorldAuthentication.implementation setup codec route verify query).run before).IsTotalQueryBound
      (if RegistrationAuthenticationHashBounds.IsHash query then 64 else 0) := by
  cases query with
  | hash request =>
    simpa only [RegistrationWorldAuthentication.implementation, QueryImpl.apply_compose,
      RegistrationWorldAuthentication.callbacks, bind_pure_comp, simulateQ_map, simulateQ_spec_query,
      PqxdhRecordLiftWorld.handler, StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff,
      RegistrationAuthenticationHashBounds.IsHash, ite_true,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost] using
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effects_draws
        (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request))) before
  | mldsa request | ed25519 request => trivial
/-- An adaptive verifier AST pays only its actual hash count; pure verification leaves have zero fee. -/
theorem program_draws (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec Value) (count : Nat)
    (bounded : work.IsQueryBoundP RegistrationAuthenticationHashBounds.IsHash count)
    (before : PqxdhRecordLiftWorld.State n) :
    ((simulateQ (RegistrationWorldAuthentication.implementation setup codec route verify) work).run before).IsTotalQueryBound (64 * count) := by
  have sourceBill := PqxdhRecordLiftCtxProgramBounds.weighted_indicator RegistrationAuthenticationHashBounds.IsHash 64 work count bounded
  exact (isQueryBoundP_true_iff _ _).mp
    (RegistrationNativePlatformPublicAdapterLiveFsClientResourceSimulation.weighted_count_run _ (fun _ => True)
      (RegistrationWorldAuthentication.implementation setup codec route verify) work _ sourceBill
      (fun query state => (isQueryBoundP_true_iff _ _).mpr (callback_draws setup codec route verify query state)) before)

/-- Complete actual Init authentication has at most its one shared transcript hash, without a caller controller cap. -/
theorem begin_draws (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) (before : PqxdhRecordLiftWorld.State n) :
    ((RegistrationWorldAuthentication.begin setup codec route verify pin packet).run before).IsTotalQueryBound 64 := by
  simpa only [RegistrationWorldAuthentication.begin, RegistrationWorldAuthentication.program,
    RegistrationWorldAuthentication.implementation, QueryImpl.simulateQ_compose, Nat.mul_one] using
      program_draws setup codec route verify (RegistrationAuthenticationExecutor.begin pin packet) 1
        (RegistrationAuthenticationHashBounds.begin_bound pin packet) before

/-- Current platform pin selection is the literal pure native selection, with no sampler bill. -/
theorem pin_draws {P : Type} (before : RegistrationServerFrontendCompiler.State n) (previous : P) :
    (((RegistrationNativePlatformSourceBuild.pin (RegistrationNativePlatformMldsaProgram.coins (Platform := P))).run before).run previous).IsTotalQueryBound 0 := by
  have selected := RegistrationNativeServerPinRecompute.native_exact before.pin before.world.world.1
  simp only [StateT.run] at selected
  simp only [RegistrationNativePlatformSourceBuild.pin, StateT.run, selected, simulateQ_pure, map_pure]
  trivial

private theorem map_apply {S A B : Type} (function : A → B) (work : StateT S ProbComp A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

/-- Actual platform authentication retains its full native and separate platform coordinates at the same64-query bound. -/
theorem platform_authenticate_draws {P : Type} (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : RegistrationServerFrontendCompiler.State n) (previous : P) :
    (((RegistrationNativePlatformSourceAccept.authenticate (RegistrationNativePlatformMldsaProgram.coins (Platform := P))
      setup codec route verify pin packet).run before).run previous).IsTotalQueryBound 64 := by
  simpa only [RegistrationNativePlatformSourceAccept.authenticate, StateT.run,
    RegistrationNativePlatformMldsaProgram.lift_coins, StateT.lift, bind_pure_comp, map_apply,
    IsTotalQueryBound, isQueryBound_map_iff] using
      begin_draws setup codec route verify pin packet before.world.world.1

/-- The actual native Server authentication wrapper adds no draw to its current World controller. -/
theorem native_authenticate_draws (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (packet : registration.InitPacket)
    (before : RegistrationServerFrontendCompiler.State n) :
    ((RegistrationServerNativeSource.authenticate setup codec route verify created packet).run before).IsTotalQueryBound 64 := by
  simpa only [RegistrationServerNativeSource.authenticate, RegistrationServerNativeSource.sourceStep,
    RegistrationWorldServerFrontend.authenticate, RegistrationServerFrontendCompiler.restore,
    StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using
      begin_draws setup codec route verify before.pin packet before.world.world.1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.callback_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.callback_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.program_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.program_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.begin_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.begin_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.pin_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.pin_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.platform_authenticate_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.platform_authenticate_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.native_authenticate_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.native_authenticate_draws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.callback_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effects_draws]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.program_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceSimulation.weighted_count_run,
  BeaconcryptCore.Computational.PqxdhRecordLiftCtxProgramBounds.weighted_indicator,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.callback_draws]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.begin_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.program_draws,
  BeaconcryptCore.Computational.RegistrationAuthenticationHashBounds.begin_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.pin_draws includes [
  BeaconcryptCore.Computational.RegistrationNativeServerPinRecompute.native_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.platform_authenticate_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.begin_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformMldsaProgram.lift_coins]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.native_authenticate_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.begin_draws]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationWorldAuthentication.begin includes [
  BeaconcryptCore.Computational.RegistrationWorldAuthentication.program,
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationWorldAuthentication.program includes [
  BeaconcryptCore.Computational.RegistrationWorldAuthentication.callbacks,
  BeaconcryptCore.Computational.RegistrationAuthenticationExecutor.begin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationWorldAuthentication.callbacks includes [
  BeaconcryptCore.Computational.RegistrationAuthenticationShared.verifyMldsa,
  BeaconcryptCore.Computational.RegistrationAuthenticationShared.verifyEd25519,
  BeaconcryptCore.Refinement.RegistrationInputs.hashBytes]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformSourceBuild.pin includes [
  BeaconcryptCore.Computational.RegistrationNativeServerPinRecompute.native]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformSourceAccept.authenticate includes [
  BeaconcryptCore.Computational.RegistrationWorldAuthentication.begin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationServerNativeSource.authenticate includes [
  BeaconcryptCore.Computational.RegistrationServerNativeSource.sourceStep,
  BeaconcryptCore.Computational.RegistrationWorldServerFrontend.authenticate]
