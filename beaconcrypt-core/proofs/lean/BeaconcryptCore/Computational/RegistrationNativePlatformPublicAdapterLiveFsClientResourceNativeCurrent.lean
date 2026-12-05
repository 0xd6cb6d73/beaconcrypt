-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicExternalWriters
/-! Actual Current administration keeps native masks, complete platform state and fallible reservations. Build and record fees are separate source obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup)
variable {n : Nat} {I KemSK P E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [primitive : AdapterSealPrimitive.Operations]
attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate
omit primitive in
private theorem map_apply {S A B : Type} (function : A → B) (work : StateT S ProbComp A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before
omit primitive in
/-- Actual retention itself consumes no random draws, including every native failure. -/
theorem retain_draws (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (accepted : agreement.ServerAgreement) (before : RegistrationServerFrontendCompiler.State n) (previous : P) :
    (((RegistrationNativePlatformServerSdk.liftNative RegistrationNativePlatformMldsaProgram.coins
      (RegistrationServerNativeSource.retain created accepted)).run before).run previous).IsTotalQueryBound 0 := by
  simp only [RegistrationNativePlatformServerSdk.liftNative, StateT.run,
    RegistrationNativePlatformMldsaProgram.lift_coins, StateT.lift, bind_pure_comp,
    IsTotalQueryBound, isQueryBound_map_iff, RegistrationServerNativeSource.retain,
    RegistrationServerNativeSource.sourceStep, RegistrationWorldServerFrontend.retain,
    RegistrationServerFrontendCompiler.restore]
  split <;> trivial
/-- Exactly the Current administrative classes; Build and record remain separate. -/
def Administrative : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain → Prop
  | .build _ _ | .record _ => False
  | _ => True
/-- Administrative native fees keep registration and packet reservations distinct. -/
def cost (registrationCap packetCap : Nat) : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain → Nat
  | .authenticate _ _ => 64
  | .reserve => registrationCap
  | .writer _ => packetCap
  | _ => 0
/-- Every actual administrative Current leaf has its concrete primitive/reservation fee. -/
theorem current_draws (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (registrationCap packetCap : Nat)
    (registrationBound : ∀ state, (reserveRegistration.run state).IsTotalQueryBound registrationCap)
    (packetBound : ∀ amount state, ((reservePackets amount).run state).IsTotalQueryBound packetCap)
    (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain)
    (administrative : Administrative query)
    (before : RegistrationNativeKemServerState.State n source) (previous : P) :
    (((RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService setup wire route created credential view failure
      allocation reserveRegistration reservePeer reserveFrame erased helper
      (RegistrationNativePlatformConcreteSource.writer reservePackets) query).run before).run previous).IsTotalQueryBound
      (cost registrationCap packetCap query) := by
  cases query with
  | build handle application | record selected => exact administrative.elim
  | pin =>
    simpa only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.server, StateT.run, map_apply,
      IsTotalQueryBound, isQueryBound_map_iff, cost] using
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.pin_draws before.server previous
  | authenticate pin packet =>
    simpa only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.server, StateT.run, map_apply,
      IsTotalQueryBound, isQueryBound_map_iff, cost] using
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.platform_authenticate_draws
          setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
          route source.verify pin packet before.server previous
  | reserve =>
    simpa only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
      StateT.run, StateT.lift, bind_pure_comp, map_apply, IsTotalQueryBound, isQueryBound_map_iff, cost] using
        registrationBound previous
  | retain accepted =>
    simpa only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.server, StateT.run, map_apply,
      IsTotalQueryBound, isQueryBound_map_iff, cost] using
        retain_draws created accepted before.server previous
  | writer selected =>
    simpa only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
      StateT.run, StateT.lift, bind_pure_comp, map_apply, IsTotalQueryBound, isQueryBound_map_iff, cost] using
        RegistrationNativePlatformPublicExternalWriters.writer_bound reservePackets packetCap packetBound selected previous
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.retain_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.retain_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.Administrative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.Administrative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.current_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.current_draws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.retain_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformServerSdk.liftNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformMldsaProgram.lift_coins,
  BeaconcryptCore.Computational.RegistrationServerNativeSource.retain]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.current_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.pin_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.platform_authenticate_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.retain_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicExternalWriters.writer_bound]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface.server,
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceBuild.pin,
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceAccept.authenticate,
  BeaconcryptCore.Computational.RegistrationNativePlatformServerSdk.liftNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceSeal.build,
  BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryKemHandler.record]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicExternalWriters.writer_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformConcreteSource.writer,
  BeaconcryptCore.Refinement.RegistrationSourceWriterBody.platform]
