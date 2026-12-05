-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk
/-! Complete pointwise fees for the literal pool-free Native/Current service. Every fee derives from the original individual primitive contracts, before source counts are instantiated for the complete live client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicExternalCaps (Caps)
variable {n : Nat} {I KemSK P E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
/-- All Current classes have their actual SDK/record/reservation source allowance. -/
def currentCost (qSign : Nat) (caps : Caps) : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain → Nat
  | .pin | .retain _ => 0
  | .authenticate _ _ => 64
  | .reserve => caps.registration
  | .build _ _ => 64 + (caps.peer + (3 * qSign + 320 + (4 * caps.bytes + 3 * caps.packet)))
  | .record query => RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.cost caps.bytes
      (RegistrationNativePlatformPublicExternalRecords.IsSend query)
  | .writer _ => caps.packet
/-- The complete ambient source keeps exact native classes and the full Current costs. -/
def cost (qSign : Nat) (caps : Caps) : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E).Domain → Nat
  | .inl query => RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost query
  | .inr query => currentCost qSign caps query
private theorem map_apply {S A B : Type} (function : A → B) (work : StateT S ProbComp A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (erased : commitment.CommitmentTranscript) (qSign : Nat) (caps : Caps)
    (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (registrationBound : ∀ state, (reserveRegistration.run state).IsTotalQueryBound caps.registration)
    (peerBound : ∀ state, (reservePeer.run state).IsTotalQueryBound caps.peer)
    (bytesBound : ∀ amount state, ((reserveFrame amount).run state).IsTotalQueryBound caps.bytes)
    (packetsBound : ∀ amount state, ((reservePackets amount).run state).IsTotalQueryBound caps.packet)
local notation "allocation" => RegistrationNativePlatformConcreteSource.rawAllocation reserveFrame
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveFrame
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
local notation "current" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService setup wire route created credential
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
include signing registrationBound peerBound bytesBound packetsBound
/-- The complete actual Current service has no caller callback cap; owned signing is derived from the original all-key primitive contract. -/
theorem current_draws (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain)
    (before : RegistrationNativeKemServerState.State n source) (previous : P) :
    (((current query).run before).run previous).IsTotalQueryBound (currentCost qSign caps query) := by
  by_cases administrative : RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.Administrative query
  · have native := RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.current_draws
      setup wire route created credential view failure allocation reserveRegistration reservePeer reserveFrame reservePackets
      erased helper caps.registration caps.packet registrationBound packetsBound query administrative before previous
    refine native.mono ?_
    cases query <;> simp_all only [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.Administrative,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.cost, currentCost, Nat.le_refl]
  · cases query <;> simp [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.Administrative] at administrative
    case build handle application =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.server, StateT.run, map_apply,
        IsTotalQueryBound, isQueryBound_map_iff, currentCost] using
          RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.build_draws
            setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
            view failure reserveFrame reservePackets (RegistrationNativeMldsa.owned source credential)
            qSign caps.bytes caps.packet (RegistrationNativePrimitiveCosts.signing_bound source qSign signing credential)
            bytesBound packetsBound reservePeer caps.peer peerBound erased handle application before.server previous
    case record selected =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
        StateT.run, map_apply, IsTotalQueryBound, isQueryBound_map_iff, currentCost] using
          RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.record_draws
            setup wire reserveFrame caps.bytes bytesBound route selected before previous
/-- The complete literal pool-free ambient handler has its concrete fee, derived solely from original individual primitive contracts. -/
theorem ambient_draws (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E).Domain)
    (before : RegistrationNativeKemServerState.State n source × P) :
    ((RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService setup checks wire route representation created credential
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before).IsTotalQueryBound
      (cost qSign caps query) := by
  cases query with
  | inl selected =>
    simpa only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff, cost] using
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.other_draws setup (RegistrationNativeWire.ledgerCodec wire)
          checks route source.verify representation created selected before.1
  | inr selected =>
    simpa only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
      RegistrationNativePlatformPackedState.pack, StateT.run, IsTotalQueryBound, isQueryBound_map_iff, cost] using
        current_draws setup wire route created credential view failure reserveRegistration reservePeer reserveFrame reservePackets
          erased qSign caps signing registrationBound peerBound bytesBound packetsBound selected before.1 before.2
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.currentCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.currentCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.current_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.current_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.ambient_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.ambient_draws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.current_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent.current_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.build_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecord.record_draws,
  BeaconcryptCore.Computational.RegistrationNativePrimitiveCosts.signing_bound]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.ambient_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.other_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.current_draws]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService includes [
  BeaconcryptCore.Computational.RegistrationNativeKemServerInterface.other,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
  BeaconcryptCore.Computational.RegistrationNativePlatformPackedState.pack]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceSeal.build,
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceAccept.authenticate,
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceBuild.pin,
  BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryKemHandler.record,
  BeaconcryptCore.Computational.RegistrationNativeMldsa.owned]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeMldsa.owned includes [
  BeaconcryptCore.Computational.RegistrationNativeMldsa.Source.sign]
