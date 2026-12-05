-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureOrdinaryInvariants
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRegistrationPhase
/-! The actual same initialized registration control supplies the pending binding, stored scalar/public-key relation and genuine indexed private KEM row needed by Finish. The proof derives them from the original constructor and complete current source program; no caller ownership, phase, pool-row or key equation is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedInvariants
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (generator sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd beaconStandard serverStandard)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalGenerators originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup originalCrypto representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveRegistration reservePeer reserveFrame reservePackets allocateJoin erased)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel (keyView)
open PqxdhSecretInputKdf (RootOutput HmacSha512)
attribute [local instance] material platform allocator ed sealing originalGenerators beaconStandard serverStandard
variable {n : Nat} (sharedTag : RootOutput) (hmac : HmacSha512)
local notation "Result" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold.Result n
local notation "profile" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold.profile (n := n) sharedTag hmac

/-- The literal caller-RNG cold constructor and same continued source computation derive all current owner invariants internally. -/
theorem cold (application : Slice U8) (outcome : Option Result) (supported : outcome ∈ support (profile application)) :
    ∃ result, outcome = some result ∧ RegistrationNativePlatformPublicAdapterLiveDisclosureOrdinaryInvariants.Holds (setup sharedTag hmac) result.1.2 := by
  let := originalCrypto sharedTag hmac
  let := originalLocal hmac
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold.profile, mem_support_bind_iff] at supported
  obtain ⟨packet, started, continued⟩ := supported
  obtain ⟨ready, returned, _owned, _owners, _pool, _sessions, _consumed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.ready sharedTag hmac ⟨packet, started⟩
  change packet.1.ready = some ready at returned
  rw [returned] at continued
  simp only [mem_support_bind_iff, mem_support_pure_iff] at continued
  obtain ⟨result, called, normal⟩ := continued
  have native := RegistrationNativePlatformPublicAdapterLiveDisclosureInitializationNativeSupport.ready
    (setup sharedTag hmac) generator view views objects ensureInit (serverEd hmac)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.ml (fun _ => rfl) (fun _ => rfl)
    () 0 0#u64 () ⟨packet, started⟩ ready returned
  have maintained := RegistrationNativePlatformPublicAdapterLiveDisclosureOrdinaryInvariants.initialized
    (setup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route (representation sharedTag hmac)
    keyView () (RegistrationNativePlatformExtractedSdkBuildNormal.allocation allocateJoin) reserveRegistration reservePeer reserveFrame erased
    (RegistrationNativePlatformConcreteSource.helper reserveFrame) (RegistrationNativePlatformConcreteSource.writer reservePackets)
    ensureInit 0 0#u64 ready.initial native
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program
      (array 32#usize ready.initial.public.identity.ed25519) ready.initial.public.mldsaPublic ready.initial.public.serverKeyId application)
    result.1.2 () result.2 result.1.1 called
  exact ⟨result, normal, maintained⟩

/-- The actual cold registration result supplies its same pending owner, coherent source binding/prekey and genuine private row for the next Finish. -/
theorem pending (application : Slice U8) (one : application.val.length = 1) (outcome : Option Result)
    (supported : outcome ∈ support (profile application)) :
    ∃ result owner initial oneTime pair, outcome = some result ∧ result.1.2.beacons[0]? = some owner ∧
      owner.phase = .initSent initial oneTime ∧ initial.control.expected_server_binding = initial.binding.server_pin.binding ∧
      owner.prekeyPublic = PqxdhRootTableInitialization.rootArray ((setup sharedTag hmac).dh.publicKey owner.prekeyScalar) ∧
      result.1.2.pool.keys[owner.kemHandle]? = some pair ∧ pair.1 = owner.kemPublic := by
  obtain ⟨result, normal, _installed, owner, initial, oneTime, found, phase⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRegistrationPhase.initialized sharedTag hmac application one outcome supported
  obtain ⟨other, returned, maintained⟩ := cold sharedTag hmac application outcome supported
  have same : other = result := Option.some.inj (returned.symm.trans normal)
  cases same
  have member := List.mem_of_getElem? found
  have coherent := maintained.2 owner member
  obtain ⟨pair, row, key⟩ := maintained.1.1.2 owner member
  refine ⟨result, owner, initial, oneTime, pair, normal, found, phase, ?_, maintained.1.2 owner member, row, key⟩
  simpa only [phase, RegistrationNativeBeaconCoherence.PhaseCoherent] using coherent

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedInvariants
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedInvariants.cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedInvariants.cold
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedInvariants.pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedInvariants.pending
