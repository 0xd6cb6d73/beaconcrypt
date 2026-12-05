-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAuthentication
/-! A distinct complete live-disclosure control configuration uses the variable source DH/HMAC dictionaries and successful peer reservation. All fields are individual primitive, sampling and collection contracts. This assembly alone asserts no reachable live session, freshness or cryptographic security. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (generator sealing)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers (lookup mapBack entry setLookup setPut mapLookup set_lookup replay_insert map_lookup)
attribute [local instance] material platform allocator ed sealing containers lookup
  originalGenerators originalContainers fallback

noncomputable def configuration (hmac : HmacSha512) :
  letI : PublicWrapperPlatform.CryptoOperations := cryptography hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterConfiguration.Configuration
    (P := Unit) (E := Unit) (R := Unit) (Error := Unit) (source := source) (setup hmac) checks := by
  letI : PublicWrapperPlatform.CryptoOperations := cryptography hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  exact {
    view := view
    views := views
    generator := generator
    agreement := agreement hmac
    entropy := entropy hmac
    kem := RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.kem
    mlGeneration := RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.ml
    edGeneration := RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.identity hmac
    prekeyGeneration := RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.prekey hmac
    kemGeneration := RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.kemGeneration hmac
    pins := RegistrationNativePlatformPublicAdapterLiveDisclosureControlAuthentication.pins
    decapsulation := RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.aligned hmac
    edFunctional := RegistrationNativePlatformPublicAdapterLiveDisclosureControlAuthentication.functional hmac
    edGetter _ := rfl
    mlGetter _ := rfl
    keyView := keyView
    converted := converted
    sealLength := sealLength hmac
    openLength := openLength hmac
    sealFailure := ()
    edFailure := ()
    initial := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.initial hmac
    reserveFrame _ := pure (.Ok ())
    reservePackets _ := pure (.Ok ())
    allocateJoin _ _ := pure (.Ok ())
    erased := ⟨Std.Array.repeat 227#usize 0#u8⟩
    parseEd input := pure (ed.parse input)
    verifyEd signed key := pure (ed.verify signed key)
    reserveRegistration := pure true
    reservePeer := pure true
    replayAllocate := replayAllocate
    replayReserve _ := by simp only [replayAllocate, map_pure]; rfl
    replayAdmission _ := by simp only [replayAllocate, map_pure]
    replayFootprint history before result after supported := by
      change (result, after) ∈ support (pure ((.Ok (), history), before) : ProbComp _) at supported
      rw [support_pure, Set.mem_singleton_iff] at supported
      cases supported
      exact fun _ => rfl
    replayMember history identifier := by
      change (⟨pure (.ok (setLookup history identifier))⟩ : AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp) _) = _
      rw [set_lookup]
      rfl
    replayInsert history identifier := ⟨setPut history identifier, rfl, replay_insert history identifier⟩
    peerAllocate := peerAllocate
    peerReserve _ := by simp only [peerAllocate, map_pure]; rfl
    peerAdmission _ := by simp only [peerAllocate, map_pure]; rfl
    peerFootprint known before result after supported := by
      change (result, after) ∈ support (pure ((.Ok (), known), before) : ProbComp _) at supported
      rw [support_pure, Set.mem_singleton_iff] at supported
      cases supported
      exact fun _ => rfl
    peerMember known identifier := by
      change (pure (RustM.ok (mapLookup known identifier).isSome) : StateT Unit ProbComp (RustM Bool)) =
        pure (RustM.ok (views.peer known identifier).isSome)
      rw [map_lookup]
      rfl
    peerInstall := installer hmac
    peerBack := mapBack
    peerLens := lens
    peerGet known key := by
      change RustM.ok (mapLookup known key) = RustM.ok (views.peer known key)
      rw [map_lookup]
      rfl
    peerBorrow known key := by
      change RustM.ok (mapLookup known key, mapBack known key) = RustM.ok (views.peer known key, mapBack known key)
      rw [map_lookup]
      rfl
  }

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration
