-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeServerPinCached
import BeaconcryptCore.Computational.RegistrationWorldAuthentication
/-! Actual Init authentication retains the exact stored Server pin. The current pin consists of the full Server binding and ML public key; both fields follow from the same accepted authentication execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerPinCoherence
open BeaconcryptCore.Refinement
variable {Auxiliary I KemSK Reader Response : Type} {base : OracleSpec I} {n : Nat}
attribute [local irreducible] RegistrationAuthenticationExecutor.execute registration.begin_init_authentication

/-- Full source authentication retains the same complete native Server pin. -/
theorem shared (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (writer : RawCtxMixedShared.Writer)
    (kdf : QueryImpl RawCtxSharedPrimitive.KdfSpec (StateT (RawCtxSharedPrimitive.SharedState Auxiliary) ProbComp))
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before after : RawCtxSharedPrimitive.SharedState Auxiliary)
    (events : List RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (supported : (.ok (events, .Accepted authenticated), after) ∈ support
      ((RegistrationAuthenticationShared.begin crypto verify writer kdf pin packet).run before)) :
    authenticated.binding.server_pin = pin := by
  obtain ⟨binding, key⟩ := RegistrationAuthenticationNative.begin_selected_pin crypto verify writer kdf pin packet before after events authenticated supported
  cases selected : authenticated.binding.server_pin
  cases pin
  simp_all only

/-- The same complete-pin result holds in the actual counter-bearing shared World authentication action. -/
theorem world (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before after : PqxdhRecordLiftWorld.State n)
    (events : List RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (supported : (.ok (events, .Accepted authenticated), after) ∈ support
      ((RegistrationWorldAuthentication.begin setup codec route verify pin packet).run before)) :
    authenticated.binding.server_pin = pin :=
  shared setup.source.crypto verify codec.frameWrite (RawCtxSourceHkdf.kdfImpl setup.source) pin packet
    (RegistrationWorldAuthentication.project before) (RegistrationWorldAuthentication.project after) events authenticated
    (RegistrationWorldAuthentication.begin_native_support setup codec route verify pin packet before after events authenticated supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerPinCoherence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerPinCoherence.shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerPinCoherence.shared
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerPinCoherence.world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerPinCoherence.world
