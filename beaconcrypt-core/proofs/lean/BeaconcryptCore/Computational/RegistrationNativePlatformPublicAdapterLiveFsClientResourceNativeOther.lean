-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar
import BeaconcryptCore.Computational.RegistrationNativeKemServerInterface
/-! Concrete sampler fees for the actual pool-free native service preserve masking, authentication, one-use retention and World effects. Zero fees do not assert unchanged native state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther
open PqxdhServerAuthExperiment (Setup Codec Checks)
variable {n : Nat} {I KemSK Reader Response : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
attribute [local irreducible] RegistrationServerNativeSource.authenticate
private theorem retain_draws (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (accepted : agreement.ServerAgreement) (before : RegistrationServerFrontendCompiler.State n) :
    ((RegistrationServerNativeSource.retain created accepted).run before).IsTotalQueryBound 0 := by
  simp only [RegistrationServerNativeSource.retain, RegistrationServerNativeSource.sourceStep,
    RegistrationWorldServerFrontend.retain, RegistrationServerFrontendCompiler.restore, StateT.run]
  split <;> simp only [map_pure]
  all_goals trivial
/-- The actual native request classes retain their individual concrete sampler fees. -/
def cost : (RegistrationNativeKemServerInterface.Ambient n source).Domain → Nat
  | .get | .put _ | .retain _ => 0
  | .authenticate _ => 64
  | .world query => RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost query
  | .primitive query => RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.serverCost query
/-- The complete actual pool-free native handler has its derived fee without a caller native-service bound. -/
theorem other_draws (setup : Setup base KemSK) (codec : Codec Reader Response) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (query : (RegistrationNativeKemServerInterface.Ambient n source).Domain) (before : RegistrationNativeKemServerState.State n source) :
    ((RegistrationNativeKemServerInterface.other setup codec checks route verify representation created query).run before).IsTotalQueryBound (cost query) := by
  cases query with
  | get | put after => trivial
  | authenticate packet =>
    simpa only [RegistrationNativeKemServerInterface.other, RegistrationNativeKemServerInterface.server,
      StateT.run, IsTotalQueryBound, isQueryBound_map_iff, cost] using
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.native_authenticate_draws
          setup codec route verify created packet before.server
  | retain accepted =>
    simpa only [RegistrationNativeKemServerInterface.other, RegistrationNativeKemServerInterface.server,
      StateT.run, IsTotalQueryBound, isQueryBound_map_iff, cost] using retain_draws created accepted before.server
  | world selected =>
    simpa only [RegistrationNativeKemServerInterface.other, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff, cost] using
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effects_draws
          selected before.server.world.world.1
  | primitive selected =>
    simpa only [RegistrationNativeKemServerInterface.other, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff, cost] using
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.server_draws
          setup checks representation created.seed selected before.server.world.auxiliary

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.other_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.other_draws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.other_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.native_authenticate_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.retain_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effects_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.server_draws]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeKemServerInterface.other includes [
  BeaconcryptCore.Computational.RegistrationNativeKemServerInterface.server,
  BeaconcryptCore.Computational.RegistrationNativeKemServerState.mask,
  BeaconcryptCore.Computational.RegistrationServerNativeSource.authenticate,
  BeaconcryptCore.Computational.RegistrationServerNativeSource.retain,
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects,
  BeaconcryptCore.Computational.RegistrationNativeKemBackend.serverOther]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationServerNativeSource.retain includes [
  BeaconcryptCore.Computational.RegistrationServerNativeSource.sourceStep,
  BeaconcryptCore.Computational.RegistrationWorldServerFrontend.retain]
