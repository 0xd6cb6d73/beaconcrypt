-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFamilyEffect
/-! Pure archival capture and ordinal annotation preserve each actual low callback category count. Lowering the native environment command then retains every admission failure and uses the original conservative ledger cells. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
variable {n : Nat} {I E KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveBytes : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (erased : commitment.CommitmentTranscript)
    (qKeygen qPacket qRegistration qEncap qPeer qSign qBytes : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (packetsBound : ∀ amount previous, ((reservePackets amount).run previous).IsTotalQueryBound qPacket)
    (originalSigning : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (registrationBound : ∀ previous, (reserveRegistration.run previous).IsTotalQueryBound qRegistration)
    (peerBound : ∀ previous, (reservePeer.run previous).IsTotalQueryBound qPeer)
    (bytesBound : ∀ amount previous, ((reserveBytes amount).run previous).IsTotalQueryBound qBytes)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
local notation "allocation" => RegistrationNativePlatformConcreteSource.rawAllocation reserveBytes
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveBytes
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
include keygenBound packetsBound originalSigning encapBound registrationBound peerBound bytesBound functional in
/-- Actual archive snapshots, selected-ordinal routing and capture updates preserve every internally derived low-callback effect allowance. -/
theorem annotated_effect (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (kind : PqxdhRecordLiftInterface.EffectKind) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    ∀ before, ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA (n := n) setup checks representation
      writer credential view failure allocation reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared query).run before).IsQueryBoundP
        (fun query => PqxdhRecordLiftInterface.effectKind query = kind)
        (LowEffectCost qKeygen qPacket qRegistration qEncap qPeer qSign qBytes kind query) := by
  intro before
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA,
    StateT.run_bind, StateT.run_map, StateT.run_get, StateT.run_modify, map_pure, pure_bind, bind_pure_comp]
  simp only [isQueryBoundP_map_iff,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.serviceA,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.zoom,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.templateService,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.shadow,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.withGet,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.lowPost, StateT.run]
  exact family_effect (setup := setup) (checks := checks) (representation := representation)
    (created := before.created) (selected := selected) (pairs := prepared.pairs) (publicKey := prepared.publicKey)
    (challenge := prepared.challenge) (reservePackets := reservePackets)
    (qKeygen := qKeygen) (qPacket := qPacket) (qRegistration := qRegistration) (qEncap := qEncap)
    (qPeer := qPeer) (qSign := qSign) (qBytes := qBytes) (keygenBound := keygenBound) (packetsBound := packetsBound)
    (credential := credential) (view := view) (failure := failure) (reserveRegistration := reserveRegistration)
    (reservePeer := reservePeer) (reserveBytes := reserveBytes) (erased := erased) (originalSigning := originalSigning)
    (encapBound := encapBound) (registrationBound := registrationBound) (peerBound := peerBound)
    (bytesBound := bytesBound) (functional := functional)
    (hide := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) (exposed := _) kind query before.entry
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.annotated_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.annotated_effect
