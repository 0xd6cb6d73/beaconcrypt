-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlModel
/-! A complete concrete current public-adapter configuration for the reachable eligibility control. Every field is an individual primitive, sampling or collection contract derived from the same source dictionaries. It deliberately refuses peer reservation after eligibility can be frozen, and supplies no protocol-security assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlCollections
open RegistrationNativePlatformPublicAdapterInitialPayloadControlModel
attribute [local instance] material platform allocator ed cryptography sealing localOperations containers lookup
  originalCrypto originalGenerators originalLocal originalContainers fallback

noncomputable def configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
    (P := Unit) (E := Unit) (R := Unit) (Error := Unit) (source := source) setup checks where
  view := view
  views := views
  generator := generator
  agreement := agreement
  entropy := entropy
  kem := RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.kem
  mlGeneration := RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.ml
  edGeneration := RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.identity
  prekeyGeneration := RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.prekey
  kemGeneration := RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.kemGeneration
  pins := RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication.pins
  decapsulation := RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.aligned
  edFunctional := RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication.functional
  edGetter _ := rfl
  mlGetter _ := rfl
  keyView := keyView
  converted := converted
  sealLength := sealLength
  openLength := openLength
  sealFailure := ()
  edFailure := ()
  initial := RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling.initial
  reserveFrame _ := pure (.Ok ())
  reservePackets _ := pure (.Ok ())
  allocateJoin _ _ := pure (.Ok ())
  erased := ⟨Std.Array.repeat 227#usize 0#u8⟩
  parseEd input := pure (ed.parse input)
  verifyEd signed key := pure (ed.verify signed key)
  reserveRegistration := pure true
  reservePeer := pure false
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
    change (result, after) ∈ support (pure ((.Err (), known), before) : ProbComp _) at supported
    rw [support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact fun _ => rfl
  peerMember known identifier := by
    change (pure (RustM.ok (mapLookup known identifier).isSome) : StateT Unit ProbComp (RustM Bool)) =
      pure (RustM.ok (views.peer known identifier).isSome)
    rw [map_lookup]
    rfl
  peerInstall := installer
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

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration.configuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration.configuration
