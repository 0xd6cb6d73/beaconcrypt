-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement
import BeaconcryptCore.Computational.RegistrationNativeStagedRootOrFailure
import BeaconcryptCore.PanicFreedom.RegistrationPublication

/-! Every supported tagged registration prefix retains the actual Server token and the pending Beacon identity and key row. The native Beacon agreement on the actual Build response completes using the same root as that consumed token. The Beacon then enters its original initial-chain stage. The control's deterministic KEM replies exclude the recipient-failure branch of the generic root comparison. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAgreement
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken (createdOutcomes created_outcomes build_token)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement (beacon_agreed)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (core)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload prefixClient)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration (outcomes prefix_reached)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (ensureInit)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData (array)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run

local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "taggedRepresentation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "Response" => PqxdhServerRegistrationPublication.Response
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
local notation "Env" => RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State
local notation "Owners" => RegistrationNativeBeaconFrontend.State control
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit control

/-- The tagged KEM encapsulation and decapsulation callbacks return the same shared word for every supported call. -/
theorem no_recipient_failure (sharedTag : RootOutput) (hmac : HmacSha512) (pool : PqxdhLiveKemBirth.Pool Unit) (handle : Nat)
    (serverInput : PqxdhServerRootPreparation.Inputs registration.InitPacket Unit PqxdhBeaconPhase2Preparation.Word32)
    (beaconInput : PqxdhBeaconPhase2Preparation.Inputs registration.AuthenticatedResponse) :
    ¬ RegistrationNativeRecipientFailure.FailureAt (taggedSetup sharedTag hmac) pool handle serverInput beaconInput := by
  rintro ⟨sample, _row, _answer, _kem, bad⟩
  apply bad
  have encapsulated := sample.encapsulatedSupport
  have decapsulated := sample.decapsulatedSupport
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.kem, simulateQ_pure, support_pure,
    Set.mem_singleton_iff] at encapsulated decapsulated
  rw [decapsulated, encapsulated]

private theorem prefix_generated (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (result : ((Option Response × Ledger) × Native) × Unit)
    (supported : some result ∈ support (outcomes (n := n) sharedTag hmac bounds)) :
    RegistrationNativeKemBirthPool.Generated (taggedSetup sharedTag hmac).baseImpl (taggedSetup sharedTag hmac).kem result.1.2.pool := by
  unfold outcomes at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨initialized, started, continued⟩ := supported
  obtain ⟨initial, rfl, _owned, _owners, _consumed, _counter, _matching, _selected, _found, _vacant⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup sharedTag hmac initialized started
  simp only [mem_support_bind_iff, mem_support_pure_iff] at continued
  obtain ⟨ordinary, called, returned⟩ := continued
  have returnedResult : result = ordinary := Option.some.inj returned
  subst result
  have projected : ((ordinary.1.1.1, ordinary.1.2), ordinary.2) ∈ support
      (((simulateQ (implementation sharedTag hmac initial.created initial.credential)
        (RegistrationNativeRawAdapter.compile wire (simulateQ (core .P)
          (prefixClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId)))).run
            initial.state).run ()) := by
    rw [← RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.ordinary sharedTag hmac initial.created initial.credential bounds .P
      (prefixClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId) initial.state (),
      support_map]
    exact Set.mem_image_of_mem _ called
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.compiled, simulateQ_map, StateT.run_map, StateT.run_map,
    support_map] at projected
  obtain ⟨typed, typedCall, typedEq⟩ := projected
  have state : typed.1.2 = ordinary.1.2 := congrArg (fun entry => entry.1.2) typedEq
  have maintained := RegistrationNativePlatformPublicAdapterLiveDisclosureOrdinaryInvariants.initialized
    (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire route (taggedRepresentation sharedTag hmac)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView ()
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.allocateJoin)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveRegistration
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePeer
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.erased
    (RegistrationNativePlatformConcreteSource.helper RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets)
    ensureInit 0 0#u64 initial started
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program
      (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId payload)
    typed.1.2 () typed.2 typed.1.1 typedCall
  rw [← state]
  exact maintained.1.1.1

/-- The real tagged response reaches a native Beacon agreement whose root matches the consumed Server token and starts initial-chain derivation. -/
theorem finish_root (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (result : ((Option Response × Ledger) × Native) × Unit)
    (supported : some (created, result) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds)) :
    ∃ encoded response owner pending oneTime token pin cache,
      result.1.1.1 = some ⟨encoded, 1#u64⟩ ∧
      RegistrationNativeWire.readResponse wire encoded = some (RegistrationNativeWire.responsePacket response) ∧
      result.1.2.beacons[0]? = some owner ∧ owner.phase = .initSent pending oneTime ∧
      Nonempty (RegistrationNativeMatchedServerInput.Receipt (n := n) (taggedSetup sharedTag hmac) checks wire route
        (taggedRepresentation sharedTag hmac) created owner oneTime token pin cache) ∧
      ∀ (adDigest : CtxRomAuth.CtxDigest) (owners : Owners) (env : Env) (middle : Native)
        (agreed : ((RustM agreement.AgreementEffect × Owners) × Env) × Native),
        middle.pool.keys = result.1.2.pool.keys →
        agreed ∈ support ((simulateQ (RegistrationNativeExperiment.trusted (taggedSetup sharedTag hmac) checks
            (taggedRepresentation sharedTag hmac) created control)
          (((simulateQ (RegistrationNativeBeaconFrontend.agreement (n := n) (taggedSetup sharedTag hmac) owner oneTime)
            (RegistrationAgreementExecutor.beacon (RegistrationResponseExecutor.acceptedResponse pending
              (RegistrationNativeWire.responsePacket response) adDigest))).run owners).run env)).run middle) →
        ∃ completed beaconInitial, agreed.1.1.1 = .ok (.BeaconComplete completed) ∧
          completed.root.bytes = token.agreement.root.bytes ∧
          registration.begin_beacon_completion completed = .ok beaconInitial := by
  obtain ⟨encoded, response, owner, pending, oneTime, token, pin, cache, reply, decoded, found, phase, ⟨receipt⟩,
    _extension, identity, ephemeral, ciphertext, expected⟩ :=
    build_token sharedTag hmac bounds created result supported
  have ordinary : some result ∈ support (outcomes (n := n) sharedTag hmac bounds) := by
    rw [← created_outcomes, support_map]
    exact ⟨some (created, result), supported, rfl⟩
  have generated := prefix_generated sharedTag hmac bounds result ordinary
  obtain ⟨reachedResult, returned, _peer, reachedOwner, reachedPending, reachedOneTime, pair,
    otherFound, otherPhase, pendingCoherent, prekey, row, publicKey⟩ :=
    prefix_reached sharedTag hmac bounds (some result) ordinary
  have sameResult : reachedResult = result := (Option.some.inj returned).symm
  subst reachedResult
  have sameOwner : reachedOwner = owner := Option.some.inj (otherFound.symm.trans found)
  subst reachedOwner
  have samePhase : RegistrationNativeBeaconFrontend.Phase.initSent reachedPending reachedOneTime = .initSent pending oneTime :=
    otherPhase.symm.trans phase
  cases samePhase
  refine ⟨encoded, response, owner, pending, oneTime, token, pin, cache, reply, decoded, found, phase, ⟨receipt⟩, ?_⟩
  intro adDigest owners env middle agreed rows called
  let accepted := RegistrationResponseExecutor.acceptedResponse pending (RegistrationNativeWire.responsePacket response) adDigest
  have coherent := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRootAux.accepted_coherent pending
    (RegistrationNativeWire.responsePacket response) adDigest pendingCoherent
  have present : middle.pool.keys[owner.kemHandle]? = some pair := by
    rw [rows]
    exact row
  obtain ⟨completed, completedEq, _finish, _owners, _keys⟩ :=
    beacon_agreed sharedTag hmac created owner oneTime owners env middle pair present accepted coherent expected agreed called
  have lowered : (.ok (.BeaconComplete completed), (agreed.1.1.2, (agreed.1.2, agreed.2))) ∈ support
      ((RegistrationNativeMldsaShared.lower (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created
        (simulateQ (RegistrationNativeBeaconFrontend.agreement (taggedSetup sharedTag hmac) owner oneTime)
          (RegistrationAgreementExecutor.beacon accepted))).run (owners, (env, middle))) := by
    simp only [RegistrationNativeMldsaShared.lower, StateT.run, support_map]
    exact ⟨agreed, called, congrArg (fun reply : RustM agreement.AgreementEffect =>
      (reply, (agreed.1.1.2, (agreed.1.2, agreed.2)))) completedEq⟩
  have generatedMiddle : RegistrationNativeKemBirthPool.Generated
      (taggedSetup sharedTag hmac).baseImpl (taggedSetup sharedTag hmac).kem middle.pool := by
    intro key keyed
    rw [rows] at keyed
    exact generated key keyed
  have compared := RegistrationNativeStagedRootOrFailure.root (taggedSetup sharedTag hmac) checks wire route
    (taggedRepresentation sharedTag hmac) created owner oneTime token pin cache receipt accepted coherent completed
    (owners, (env, middle)) (agreed.1.1.2, (agreed.1.2, agreed.2)) lowered generatedMiddle
    ⟨pair, present, publicKey⟩ prekey identity ephemeral ciphertext
  have sameRoot : completed.root.bytes = token.agreement.root.bytes := by
    rcases compared with same | ⟨input, _state, _collected, failure⟩
    · exact same.symm
    · exact (no_recipient_failure sharedTag hmac middle.pool owner.kemHandle receipt.root.collected input failure).elim
  obtain ⟨beaconInitial, began⟩ := BeaconcryptCore.PanicFreedom.RegistrationPublication.begin_beacon_completion_total completed
  exact ⟨completed, beaconInitial, completedEq, sameRoot, began⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAgreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAgreement.no_recipient_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAgreement.no_recipient_failure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAgreement.finish_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAgreement.finish_root
