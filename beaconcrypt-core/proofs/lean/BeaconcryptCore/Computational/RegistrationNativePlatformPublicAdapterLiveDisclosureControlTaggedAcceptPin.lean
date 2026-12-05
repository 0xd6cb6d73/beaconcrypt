-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAuthentication
/-! The actual shared-cache authentication and eight-call agreement are joined to the newly retained source capability. Its complete current Server pin and pending Server binding are derived internally for the subsequent real Build gates; no accepted-token or root equation is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptPin
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveRegistration)
variable {n : Nat} {Reader Response : Type}
local notation "Server" => RegistrationServerFrontendCompiler.State n
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate

/-- Actual complete authentication, agreement and session insertion retain a live capability whose full pin matches the same returned Server. -/
theorem afterPin (sharedTag : RootOutput) (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : Server) (empty : before.consumed = [])
    (previous : Unit) (result : (RustM (Option Nat) × Server) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformSourceAccept.afterPin coins (setup sharedTag hmac) codec checks
      (StateT.lift reserveRegistration) route source.verify (representation sharedTag hmac) created packet (.ok (.Some before.pin))).run before).run previous)) :
    ∃ accepted, result.1.1 = .ok (some before.sessions.length) ∧
      result.1.2.sessions[before.sessions.length]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) ∧
      accepted.binding.server_pin = result.1.2.pin ∧ accepted.pending.server_binding = result.1.2.pin.binding := by
  simp only [RegistrationNativePlatformSourceAccept.afterPin, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨checked, called, continued⟩ := supported
  obtain ⟨events, authenticated, successful, selectedPin, checkedPin, consumed, sessions⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAuthentication.authenticate sharedTag hmac codec route packet identity keys
      identityRead tupleRead before previous checked called
  rw [successful] at continued
  obtain ⟨accepted, returned, live, actualBinding, actualServerBinding, resultPin⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAccepted.afterAuthentication sharedTag hmac created packet authenticated
      checked.1.2 (consumed.trans empty) checked.2 result continued
  have currentPin : result.1.2.pin = before.pin := resultPin.trans checkedPin
  have agreementPin : accepted.binding.server_pin = before.pin :=
    (congrArg session.RegistrationBinding.server_pin actualBinding).trans selectedPin
  refine ⟨accepted, by simpa only [sessions] using returned, by simpa only [sessions] using live,
    agreementPin.trans currentPin.symm, ?_⟩
  exact (actualServerBinding.trans (congrArg session.ServerAuthenticationPin.binding selectedPin)).trans
    (congrArg session.ServerAuthenticationPin.binding currentPin).symm


/-- The actual pure pin helper and complete source Accept retain the new capability with both current owner gates proved internally. -/
theorem accept (sharedTag : RootOutput) (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : Server) (empty : before.consumed = [])
    (previous : Unit) (result : (RustM (Option Nat) × Server) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformSourceAccept.accept coins (setup sharedTag hmac) codec checks
      reserveRegistration route source.verify (representation sharedTag hmac) created packet).run before).run previous)) :
    ∃ accepted, result.1.1 = .ok (some before.sessions.length) ∧
      result.1.2.sessions[before.sessions.length]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) ∧
      accepted.binding.server_pin = result.1.2.pin ∧ accepted.pending.server_binding = result.1.2.pin.binding := by
  have pinRun : (RegistrationNativePlatformSourceBuild.pin coins).run before = pure (.ok (.Some before.pin), before) :=
    RegistrationNativePlatformSourceBuild.pin_exact coins before
  unfold RegistrationNativePlatformSourceAccept.accept at supported
  rw [RegistrationNativePlatformSourceAccept.acceptWith_run, pinRun, pure_bind] at supported
  exact afterPin sharedTag hmac codec route created packet identity keys identityRead tupleRead before empty previous result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptPin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptPin.afterPin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptPin.afterPin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptPin.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptPin.accept
