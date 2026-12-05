-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPacket
import BeaconcryptCore.Computational.PqxdhDeploymentPublishedTuple
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityOutgoing
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate
import BeaconcryptCore.Computational.RegistrationNativeBeaconCreateEntry
import BeaconcryptCore.Computational.RegistrationNativeBeaconBirth
import BeaconcryptCore.Computational.RegistrationNativeMldsaSubstitution
import BeaconcryptCore.Computational.RegistrationWorldAuthentication
/-! The stronger live-disclosure source authenticates its same decoded tuple through the original shared World/cache and repeated pin hash, preserving the actual replay and session tables. These support laws expose no source secret and assume no complete run success. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityAuthSource
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
attribute [local instance] material platform allocator ed sealing originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback beaconStandard serverStandard
variable (hmac : HmacSha512)



open PqxdhRefinement
open PqxdhEd25519EufCma
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityIncoming (Successful)
variable {n : Nat} {Platform Reader Response A : Type}
attribute [local irreducible] RegistrationWorldAuthentication.begin RegistrationWorldAuthentication.program
  RegistrationNativeServerPinRecompute.native

private theorem map_apply {S X Y : Type} (observe : X → Y) (work : StateT S ProbComp X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem prob_support (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (work : ProbComp A)
    (before : Platform) (result : A × Platform) (supported : result ∈ support ((simulateQ coins work).run before)) :
    result.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset coins work before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, supported, rfl⟩

/-- The actual shared-cache World interpretation preserves source authentication success on the same publicly decoded tuple. -/
theorem world (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) (identity : Ed25519PublicKey) (keys : Phase1KeyTuple)
    (identityRead : parseIdentity (absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : PqxdhRecordLiftWorld.State n)
    (result : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × PqxdhRecordLiftWorld.State n)
    (supported : result ∈ support ((RegistrationWorldAuthentication.begin (setup hmac) codec route source.verify pin packet).run before)) :
    Successful result.1 := by
  unfold RegistrationWorldAuthentication.begin at supported
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPacket.authenticate hmac pin packet identity keys identityRead tupleRead result.1
  apply OracleComp.support_simulateQ_run'_subset (PqxdhRecordLiftWorld.handler (setup hmac) codec route) _ before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, supported, rfl⟩

/-- Stateful platform sampling preserves the whole successful authentication and leaves the actual replay/session tables intact. -/
theorem authenticate (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) (identity : Ed25519PublicKey) (keys : Phase1KeyTuple)
    (identityRead : parseIdentity (absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : RegistrationServerFrontendCompiler.State n) (previous : Platform)
    (result : (RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × RegistrationServerFrontendCompiler.State n) × Platform)
    (supported : result ∈ support (((RegistrationNativePlatformSourceAccept.authenticate coins (setup hmac) codec route source.verify pin packet).run before).run previous)) :
    Successful result.1.1 ∧ result.1.2.consumed = before.consumed ∧ result.1.2.sessions = before.sessions := by
  simp only [RegistrationNativePlatformSourceAccept.authenticate, StateT.run, map_apply, support_map] at supported
  obtain ⟨drawn, sampled, returned⟩ := supported
  have actual := prob_support coins _ previous drawn sampled
  have good := world hmac codec route pin packet identity keys identityRead tupleRead before.world.world.1 drawn.1 actual
  refine ⟨?_, ?_, ?_⟩
  · have reply : result.1.1 = drawn.1.1 := (congrArg (fun value => value.1.1) returned).symm
    rw [reply]
    exact good
  · rw [← returned]
    rfl
  · rw [← returned]
    rfl

/-- The literal pure pin helper returns the real retained pin and preserves actual replay/session ownership. -/
theorem pin (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (before : RegistrationServerFrontendCompiler.State n) (previous : Platform)
    (result : (RustM (core.option.Option session.ServerAuthenticationPin) × RegistrationServerFrontendCompiler.State n) × Platform)
    (supported : result ∈ support (((RegistrationNativePlatformSourceBuild.pin coins).run before).run previous)) :
    ∃ current, result.1.1 = .ok (.Some current) ∧ result.1.2.consumed = before.consumed ∧ result.1.2.sessions = before.sessions ∧
      current.binding = before.pin.binding ∧ current.public_key = before.pin.public_key := by
  simp only [RegistrationNativePlatformSourceBuild.pin, StateT.run, map_apply, support_map] at supported
  obtain ⟨drawn, sampled, returned⟩ := supported
  have actual := prob_support coins _ previous drawn sampled
  change drawn.1 ∈ support ((RegistrationNativeServerPinRecompute.native before.pin.binding before.pin.public_key).run before.world.world.1) at actual
  rw [RegistrationNativeServerPinRecompute.native_run] at actual
  simp only [mem_support_pure_iff] at actual
  refine ⟨⟨before.pin.binding, before.pin.public_key⟩, ?_, ?_, ?_, rfl, rfl⟩
  · exact (congrArg (fun value => value.1.1) returned).symm.trans (congrArg Prod.fst actual)
  · rw [← returned]
    rfl
  · rw [← returned]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityAuthSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityAuthSource.world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityAuthSource.world
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityAuthSource.authenticate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityAuthSource.authenticate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityAuthSource.pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityAuthSource.pin
