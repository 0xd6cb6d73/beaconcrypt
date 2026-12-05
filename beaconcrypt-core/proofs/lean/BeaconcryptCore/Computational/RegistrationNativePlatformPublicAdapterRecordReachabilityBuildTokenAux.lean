-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildDecoded
import BeaconcryptCore.Computational.RegistrationNativeServerPublicContents
import BeaconcryptCore.Computational.RegistrationNativeServerBindingReceipt
import BeaconcryptCore.Computational.RegistrationNativeBundleInitReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks
import BeaconcryptCore.Computational.RegistrationCredentialBridge
import BeaconcryptCore.Computational.RegistrationNativeMatchedServerInput
import BeaconcryptCore.Computational.RegistrationNativePlatformAcceptCut
import BeaconcryptCore.Computational.RegistrationNativePlatformAcceptCache
import BeaconcryptCore.Computational.RegistrationNativePlatformBuildCache
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementComplete

/-! Successful actual tagged Build bytes retain the Server identity, ephemeral key and KEM ciphertext of the same one-use completion cut. The original serialized Init determines the reached Beacon tuple. The successful Accept supplies the consumed token and its precise native root receipt from that tuple. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source credential material platform allocator ed)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel (keyView)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveRegistration reservePeer reserveFrame reservePackets erased)
attribute [local instance] material platform allocator ed sealing
attribute [local irreducible] RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformSourceAccept.authenticate
  RegistrationServerNativeSource.agree RegistrationServerNativeSource.retain

variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit source
local notation "Created" => PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "allocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveFrame
local notation "owned" => RegistrationNativeMldsa.owned source credential
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "cacheOf" => RegistrationNativeWorldCache.cache

/-- The decoded response of a supported successful Build identifies its actual taken token and the configured Server identity. -/
theorem build_fields (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (handle : Nat) (application : Option (Slice U8)) (assigned : U64) (raw : Pqxdh.Bytes)
    (before after : Native) (previous next : Unit)
    (supported : ((.ok (some (assigned, raw)), after), next) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.build handle application))).run before).run previous)) :
    ∃ token response,
      before.server.sessions[handle]? = some (some token) ∧
      RegistrationNativeWire.readResponse wire raw = some (RegistrationNativeWire.responsePacket response) ∧
      (RegistrationNativeWire.responsePacket response).public.identity_key = before.server.pin.binding.identity_public_key ∧
      (RegistrationNativeWire.responsePacket response).public.ephemeral_key = token.agreement.pending.ephemeral_public_key ∧
      (RegistrationNativeWire.responsePacket response).public.kem_cipher_text = token.agreement.pending.kem_ciphertext ∧
      cacheOf before ≤ cacheOf after := by
  obtain ⟨vector, bytes, called⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildSource.operation
    sharedTag hmac created handle application assigned raw before after previous next supported
  obtain ⟨cut, hashed, response, candidate, _binding, fields, _encoded, decoded⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureBuildResponseView.build coins (setup sharedTag hmac)
      (RegistrationNativeWire.ledgerCodec wire) keyView () allocation erased reservePeer owned helper reservePackets
      handle application assigned vector before.server after.server previous next called
  obtain ⟨controlEq, pinEq, tokenEq, applicationEq⟩ := RegistrationNativeServerBindingReceipt.lookup_fields
    cut.current.control cut.pinned cut.token cut.plaintext cut.lookup cut.lookupStarted
  have selected := cut.occupancyResumed
  rw [PeerOwnership.completion_lookup_resume] at selected
  simp only [controlEq, pinEq, tokenEq, applicationEq] at selected
  obtain ⟨digest, resumed⟩ := RegistrationNativePlatformServerSdk.adHash_resume_receipt
    coins cut.pendingAd cut.located cut.hashed cut.lookupPlatform cut.hashPlatform cut.initial cut.adHashCalled
  have admitted : RegistrationAd.ServerAdmission cut.current.control cut.pinned
      (if cut.occupied then .Occupied else .Available) cut.token.agreement cut.plaintext cut.initial :=
    ⟨cut.pendingAd, digest, selected, resumed⟩
  have sourceFields := RegistrationNativeServerPublicContents.initial cut.current.control cut.pinned
    (if cut.occupied then .Occupied else .Available) cut.token.agreement cut.plaintext cut.initial admitted
  have pinned := cut.pinCalled
  rw [RegistrationNativePlatformSourceBuild.pin_exact] at pinned
  simp only [StateT.run_pure, mem_support_pure_iff] at pinned
  have stored := congrArg (fun pair => pair.1.1) pinned
  have pinnedEq : cut.pinned = cut.current.pin := by
    simpa only [RustM.ok.injEq, Option.some.injEq] using stored
  have taken := cut.tokenTaken
  have row : before.server.sessions[handle]? = some (some cut.token) := by
    cases slot : before.server.sessions[handle]? with
    | none => simp [RegistrationServerSdkSource.take, slot] at taken
    | some selected =>
      cases selected with
      | none => simp [RegistrationServerSdkSource.take, slot] at taken
      | some token =>
        have same := congrArg Prod.fst taken
        simp only [RegistrationServerSdkSource.take, slot, Option.some.injEq] at same
        rw [same]
  have currentPin : cut.current.pin = before.server.pin := by
    simp only [RegistrationServerSdkSource.take, row, Prod.mk.injEq] at taken
    exact (congrArg RegistrationServerFrontendCompiler.State.pin taken.2).symm
  have growth := RegistrationNativePlatformBuildCache.build coins (setup sharedTag hmac)
    (RegistrationNativeWire.ledgerCodec wire) keyView () allocation erased reservePeer owned helper
    (RegistrationNativePlatformConcreteSource.writer reservePackets) handle application before.server previous
    ((.ok (some (assigned, vector)), after.server), next) called
  refine ⟨cut.token, response, row, ?_, ?_, ?_, ?_, growth⟩
  · change RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire raw = _
    rw [bytes]
    exact decoded
  · exact fields.1.trans ((congrArg pqxdh.ServerRegistrationCandidate.server_identity_public_key candidate).trans
      (sourceFields.1.trans (congrArg (fun pin => pin.binding.identity_public_key) (pinnedEq.trans currentPin))))
  · exact fields.2.1.trans ((congrArg pqxdh.ServerRegistrationCandidate.ephemeral_public_key candidate).trans sourceFields.2.2.1)
  · exact fields.2.2.1.trans ((congrArg pqxdh.ServerRegistrationCandidate.kem_ciphertext candidate).trans sourceFields.2.2.2)

/-- The actual serialized Init is the same filled tuple retained by its exact stored pending owner. -/
theorem bundle_fields (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (before after : Native) (ownerFound : before.beacons[index]? = some owner) (previous next : Unit) (raw : Pqxdh.Bytes)
    (supported : ((.ok (some raw), after), next) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.bundle index))).run before).run previous)) :
    ∃ current pending oneTime packet, after.beacons[index]? = some current ∧
      current.phase = .initSent pending oneTime ∧
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet ∧
      pending.control.expected_server_binding = owner.pin.binding ∧
      RegistrationCredentialBridge.parsedPacket packet = some (PqxdhHeadlineBridges.typedVerified {
        beacon_identity_public_key := PqxdhRootTableInitialization.rootArray ((setup sharedTag hmac).joint.publicKeys current.identitySeed).ed25519,
        beacon_prekey_public_key := current.prekeyPublic,
        beacon_one_time_public_key := PqxdhRootTableInitialization.rootArray ((setup sharedTag hmac).dh.publicKey oneTime),
        beacon_pq_public_key := RegistrationNativeBeaconFrontend.pqArray current.kemPublic }) := by
  let plain := RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac
  let converted := RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation hmac
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle.typed_bundle] at supported
  change ((.ok (some raw), after), next) ∈ support
    (((RegistrationNativePlatformExperiment.bundle coins plain checks converted created source
      (RegistrationNativePlatformConcreteSource.writer reservePackets) index).run before).run previous) at supported
  have reserveExact : reservePackets = RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.reservePackets := rfl
  rw [reserveExact, RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.bundle] at supported
  have original : (.ok (some raw), after) ∈ support
      ((RegistrationNativeExperiment.handler plain checks RegistrationNativeConcreteCodec.wire route converted created source credential
        (.inr (.bundle index))).run before) :=
    RegistrationNativePlatformHashReceipt.native_support coins _ _ previous next supported
  obtain ⟨prior, current, oneTime, pending, started, hashing, _digest, view, priorFound, found, phase, same, _beforePhase,
    startedRun, validated, fixed, attached, _cached, pendingControl, _pin, _identity, _hash, encoded, fields, _retained⟩ :=
    RegistrationNativeBundleInitReceipt.typed_receipt plain checks RegistrationNativeConcreteCodec.wire route
      converted created credential index before after raw original
  rw [ownerFound] at priorFound
  have priorEq : owner = prior := Option.some.inj priorFound
  subst prior
  have startEq : hashing.state.started = started := congrArg Prod.fst fixed
  obtain ⟨exactStart, computed, _validated, expected, _identity⟩ := PqxdhSurface.beacon_start_validates
    ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs plain owner)
    ⟨PqxdhRootTableInitialization.rootArray (plain.dh.publicKey oneTime)⟩
  have exactEq : exactStart = started := RustM.ok.inj (computed.symm.trans startedRun)
  have pin : pending.control.expected_server_binding = owner.pin.binding := by
    rw [pendingControl, startEq, ← exactEq]
    exact expected
  have sameIdentity := congrArg (fun value : RegistrationNativeBeaconFrontend.Owner source => value.identitySeed) same
  have samePrekey := congrArg (fun value : RegistrationNativeBeaconFrontend.Owner source => value.prekeyPublic) same
  have sameKem := congrArg (fun value : RegistrationNativeBeaconFrontend.Owner source => value.kemPublic) same
  simp only [RegistrationNativeOwnerFields.metadata] at sameIdentity samePrekey sameKem
  refine ⟨current, pending, oneTime, RegistrationNativeWire.initPacket view, found, phase,
    RegistrationNativeConcreteCodec.init_readback view raw encoded, pin, ?_⟩
  apply RegistrationCredentialBridge.credential_parsed
  refine ⟨started.message, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [RegistrationNativeWire.initPacket, fields, RegistrationSigningContinuations.retainedFields, startEq]
  · simpa only [RegistrationNativeWire.initPacket, fields, RegistrationSigningContinuations.retainedFields] using attached.1.symm
  · simpa only [RegistrationNativeWire.initPacket, fields, RegistrationSigningContinuations.retainedFields] using attached.2.1.symm
  · simpa only [RegistrationNativeWire.initPacket, fields, RegistrationSigningContinuations.retainedFields] using attached.2.2.symm
  · rw [sameIdentity, samePrekey, sameKem]
    exact validated

/-- Earlier authentication and agreement retain the exact private root receipt for the token stored by this Accept. -/
theorem accept_receipt (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (packet : registration.InitPacket) (before after : Native) (previous next : Unit)
    (handle : Nat) (token : peer.ConsumedRegistration) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (cache : CtxRomAuth.CtxRO.QueryCache)
    (empty : before.server.consumed = []) (row : after.server.sessions[handle]? = some (some token))
    (extension : cacheOf after ≤ cache)
    (tuple : RegistrationCredentialBridge.parsedPacket packet = some (PqxdhHeadlineBridges.typedVerified {
      beacon_identity_public_key := PqxdhRootTableInitialization.rootArray ((setup sharedTag hmac).joint.publicKeys owner.identitySeed).ed25519,
      beacon_prekey_public_key := owner.prekeyPublic,
      beacon_one_time_public_key := PqxdhRootTableInitialization.rootArray ((setup sharedTag hmac).dh.publicKey oneTime),
      beacon_pq_public_key := RegistrationNativeBeaconFrontend.pqArray owner.kemPublic }))
    (supported : ((.ok (some handle), after), next) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.accept packet))).run before).run previous)) :
    Nonempty (RegistrationNativeMatchedServerInput.Receipt (n := n) (setup sharedTag hmac) checks wire route
      (representation sharedTag hmac) created owner oneTime token before.server.pin cache) := by
  let tagged := setup sharedTag hmac
  let converted := representation sharedTag hmac
  let codec := RegistrationNativeWire.ledgerCodec wire
  let accept := RegistrationNativePlatformSourceAccept.accept (n := n) coins tagged codec checks reserveRegistration route source.verify converted created packet
  change ((.ok (some handle), after), next) ∈ support (do
    let inner ← (accept.run before.server).run previous
    pure ((inner.1.1, {before with parsedAccepts := before.parsedAccepts + 1, server := inner.1.2}), inner.2)) at supported
  simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨inner, called, returned⟩ := supported
  have sourceCall : ((.ok (some handle), after.server), next) ∈ support ((accept.run before.server).run previous) := by
    have exactInner := congrArg (fun value : (RustM (Option Nat) × Native) × Unit => ((value.1.1, value.1.2.server), value.2)) returned
    rw [exactInner]
    exact called
  obtain ⟨cut⟩ := RegistrationNativePlatformAcceptCut.accept coins tagged codec checks reserveRegistration route source.verify converted
    created packet before.server after.server previous next handle sourceCall
  have checked := RegistrationNativePlatformAcceptCut.authentication coins tagged codec checks reserveRegistration route source.verify converted
    created packet before.server after.server previous next handle cut
  have pinned := cut.pinCalled
  rw [RegistrationNativePlatformSourceBuild.pin_exact] at pinned
  simp only [StateT.run_pure, mem_support_pure_iff] at pinned
  have pinnedEq : cut.pinned = before.server := congrArg (fun result => result.1.2) pinned
  have frame := RegistrationNativeTokenCacheSource.authenticate_frame tagged codec route source.verify created packet cut.pinned cut.checked _ checked
  have fresh : cut.checked.consumed = [] :=
    frame.2.2.1.trans ((congrArg RegistrationServerFrontendCompiler.State.consumed pinnedEq).trans empty)
  have retained := cut.continued
  have quiet := RegistrationNativePlatformAcceptCache.afterAuthentication coins tagged checks reserveRegistration converted created
    packet cut.authenticated cut.checked cut.authPlatform ((.ok (some handle), after.server), next) retained
  have cacheEq : cacheOf after = cut.checked.world.world.1.primitive.2 := by
    simpa only [RegistrationNativeInitFinal.summary, RegistrationNativeWorldCache.cache] using
      congrArg (fun value : RegistrationSigningShared.State => value.2) quiet
  have reserved : (StateT.lift reserveRegistration :
      StateT (RegistrationServerFrontendCompiler.State n) (StateT Unit ProbComp) Bool) = pure true := rfl
  have suffix : (RegistrationNativePlatformServerSdk.afterAuthentication coins tagged checks
      (StateT.lift reserveRegistration) converted created packet cut.authenticated).run cut.checked = (do
        let agreed ← simulateQ coins ((RegistrationServerNativeSource.agree tagged checks converted created packet cut.authenticated).run cut.checked)
        match agreed.1 with
        | .fail error => pure (.fail error, agreed.2)
        | .div => pure (.div, agreed.2)
        | .ok (.ServerComplete accepted) => simulateQ coins ((RegistrationServerNativeSource.retain created accepted).run agreed.2)
        | .ok _ => pure (.ok none, agreed.2)) := by
    simp only [RegistrationNativePlatformServerSdk.afterAuthentication, reserved, StateT.run_bind, StateT.run_get,
      pure_bind, fresh, List.contains_nil, Bool.false_eq_true, ite_false, ite_true]
    apply bind_congr
    rintro ⟨reply, afterAgreement⟩
    cases reply with
    | fail error => rfl
    | div => rfl
    | ok effect => cases effect <;> rfl
  rw [suffix] at retained
  simp only [StateT.run_bind, mem_support_bind_iff] at retained
  obtain ⟨agreed, agreedCall, continued⟩ := retained
  have native := RegistrationNativePlatformHashReceipt.native_support coins _ agreed.1 cut.authPlatform agreed.2 agreedCall
  obtain ⟨accepted, completed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementComplete.agree sharedTag hmac created packet
      cut.authenticated cut.checked fresh agreed.1 native
  have agreedFrame := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementComplete.agree_frame sharedTag hmac
    created packet cut.authenticated cut.checked agreed.1 native
  rw [completed] at continued
  change ((.ok (some handle), after.server), next) ∈ support
    ((simulateQ coins ((RegistrationServerNativeSource.retain created accepted).run agreed.1.2)).run agreed.2) at continued
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.retain created accepted agreed.1.2
    (agreedFrame.2.2.1.trans fresh)] at continued
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
  have handleEq : handle = agreed.1.2.sessions.length := by
    have value := congrArg (fun result => result.1.1) continued
    exact Option.some.inj (RustM.ok.inj value)
  have slots : after.server.sessions = agreed.1.2.sessions ++ [some ⟨accepted⟩] :=
    congrArg (fun result => result.1.2.sessions) continued
  have expectedRow : after.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) := by
    rw [slots, handleEq]
    simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  have agreementEq : token.agreement = accepted :=
    congrArg peer.ConsumedRegistration.agreement (Option.some.inj (Option.some.inj (row.symm.trans expectedRow)))
  have completedNative : (.ok (.ServerComplete token.agreement), agreed.1.2) ∈ support
      ((RegistrationServerNativeSource.agree tagged checks converted created packet cut.authenticated).run cut.checked) := by
    simpa only [agreementEq, ← completed, Prod.eta] using native
  obtain ⟨root⟩ := RegistrationNativeTokenRootReceipt.agree tagged checks converted created packet cut.authenticated
    token.agreement cut.checked agreed.1.2 completedNative
  have parsed := RegistrationNativeInitTupleAgreement.parsed tagged codec route source.verify created packet cut.pinned cut.checked
    cut.events cut.authenticated checked
  have exactTuple := PqxdhHeadlineBridges.typedVerified_injective (Option.some.inj (parsed.symm.trans tuple))
  exact ⟨⟨cut.pinned, packet, cut.events, cut.authenticated, cut.checked, agreed.1.2, checked, completedNative, root,
    exactTuple, congrArg RegistrationServerFrontendCompiler.State.pin pinnedEq, cacheEq ▸ extension⟩⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux.build_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux.build_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux.bundle_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux.bundle_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux.accept_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux.accept_receipt
