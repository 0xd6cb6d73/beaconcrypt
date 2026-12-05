-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeAdHashCache
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken
import BeaconcryptCore.Computational.RegistrationNativeAdInitFields
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceBuildCut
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

/-! The honest fixture retains the exact attached Init buffers along its literal Bundle and Accept path. These local receipts use source field copying and codec readback directly, so no hash-collision exclusion is required. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux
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

/-- The actual outgoing Init contains the pending capability's complete four attached buffers. -/
theorem bundle_init_fields (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (index : Nat) (before after : Native) (previous next : Unit) (raw : Pqxdh.Bytes)
    (supported : ((.ok (some raw), after), next) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.bundle index))).run before).run previous)) :
    ∃ owner pending oneTime packet, after.beacons[index]? = some owner ∧
      owner.phase = .initSent pending oneTime ∧
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet ∧
      RegistrationAuthentication.ownedFields packet = pending.binding.init_fields := by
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
  obtain ⟨_prior, owner, oneTime, pending, _started, hashing, _digest, view, _priorFound, found, phase,
    _same, _beforePhase, _startedRun, _validated, _fixed, _attached, _cached, _control, _pin, _identity,
    _hash, encoded, fields, retained⟩ :=
    RegistrationNativeBundleInitReceipt.typed_receipt plain checks RegistrationNativeConcreteCodec.wire route converted
      created credential index before after raw original
  refine ⟨owner, pending, oneTime, RegistrationNativeWire.initPacket view, found, phase,
    RegistrationNativeConcreteCodec.init_readback view raw encoded, ?_⟩
  rw [retained]
  simp only [RegistrationAuthentication.ownedFields, RegistrationNativeWire.initPacket, fields,
    RegistrationSigningContinuations.retainedFields, RegistrationNativeInitTupleSource.ownedFields]

/-- Successful actual Accept stores the original received Init buffers in its selected one-use token. -/
theorem accept_init_fields (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (packet : registration.InitPacket) (before after : Native) (previous next : Unit)
    (handle : Nat) (token : peer.ConsumedRegistration)
    (empty : before.server.consumed = []) (row : after.server.sessions[handle]? = some (some token))
    (supported : ((.ok (some handle), after), next) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.accept packet))).run before).run previous)) :
    token.agreement.binding.init_fields = RegistrationAuthentication.ownedFields packet := by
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
  have binding := congrArg (fun accepted : agreement.ServerAgreement => accepted.binding) root.completedEq
  exact (congrArg (fun value : session.RegistrationBinding => value.init_fields) binding).trans
    (RegistrationNativeAdInitFields.authenticated_fields tagged codec route source.verify created packet
      cut.pinned cut.checked cut.events cut.authenticated checked)

private theorem pure_apply {S A : Type} (value : A) (before : S) :
    (pure value : StateT S ProbComp A) before = pure (value, before) := rfl

private theorem capability_known (key : U64) (binding : PqxdhRecordLiftInterface.PeerBinding)
    (kernel : ratchet.concrete.ConcreteRatchetKernel) (before after : RegistrationServerRootCompiler.Local n)
    (previous next : Unit)
    (supported : ((true, after), next) ∈ support
      (((RegistrationNativePlatformServerCompletion.capability coins (.installServer key binding (.known kernel))).run before).run previous)) :
    ∃ server peer, after.world.1.server = some server ∧ server.records.server.peers key = some peer ∧ peer.kernel = kernel := by
  unfold RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformServerCompletion.liftNative
    RegistrationWorldServerCompletion.capability PqxdhRecordLiftWorld.effects PqxdhRecordLiftWorld.capability at supported
  dsimp only [StateT.run, PqxdhRecordLiftWorld.chargeEffect] at supported
  cases found : before.world.1.server with
  | none => simp [PqxdhRecordLiftWorld.installServer, found, pure_apply] at supported
  | some server =>
    simp only [PqxdhRecordLiftWorld.installServer, StateT.run, found, PqxdhRecordLiftWorld.Unused] at supported
    split at supported
    next admitted =>
      simp only [PqxdhRecordLiftWorld.resolve, PqxdhRecordLiftWorld.markUsed, pure_apply,
        pure_bind, map_pure, simulateQ_pure, mem_support_pure_iff, Prod.mk.injEq] at supported
      obtain ⟨⟨_reply, same⟩, _platform⟩ := supported
      rw [same]
      refine ⟨_, _, rfl, Function.update_self key _ _, rfl⟩
    next refused => simp [pure_apply, simulateQ_pure] at supported

private theorem install_contents (control : pqxdh.ServerState)
    (published : registration.PublishedServerResponse (alloc.vec.Vec U8))
    (completed : peer.PublishedPeer (alloc.vec.Vec U8))
    (before after : RegistrationServerRootCompiler.Local n) (previous next : Unit)
    (supported : ((.ok (.Ok completed), after), next) ∈ support
      (((RegistrationNativePlatformServerCompletion.installWith
        (RegistrationNativePlatformServerCompletion.capability coins) control published).run before).run previous)) :
    completed.encoded = published.encoded ∧ ∃ server peer, after.world.1.server = some server ∧
      server.records.server.peers completed.key_id = some peer ∧ peer.kernel = published.kernel := by
  obtain ⟨admission, began, retained⟩ := PeerOwnership.peer_insert_begin_retains control published
  unfold RegistrationNativePlatformServerCompletion.installWith at supported
  rw [began] at supported
  cases admission with
  | Err prior =>
    simp only [RegistrationNativePlatformServerCompletion.continueResult, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
  | Ok pending =>
    simp only [RegistrationNativePlatformServerCompletion.continueResult,
      PeerOwnership.peer_insert_request, RegistrationNativePlatformServerCompletion.continueWith,
      PeerOwnership.peer_insert_parts, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨inserted, called, returned⟩ := supported
    rw [PeerOwnership.publication_finish] at returned
    cases answer : inserted.1.1 with
    | false =>
      simp only [answer, Bool.false_eq_true, ite_false, StateT.run_pure, mem_support_pure_iff] at returned
      cases returned
    | true =>
      simp only [answer, ite_true, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq,
        RustM.ok.injEq, core.result.Result.Ok.injEq] at returned
      obtain ⟨⟨same, state⟩, platform⟩ := returned
      have capCall : ((true, inserted.1.2), inserted.2) ∈ support
          (((RegistrationNativePlatformServerCompletion.capability coins (.installServer pending.peer.binding.assigned_key_id
            (PqxdhRecordLiftInterface.PeerBinding.ofSession pending.peer.binding) (.known pending.peer.ratchet))).run before).run previous) := by
        have exactInner : ((true, inserted.1.2), inserted.2) = inserted := by rw [← answer]
        exact exactInner.symm ▸ called
      obtain ⟨server, storedPeer, found, stored, kernel⟩ := capability_known _ _ _ before inserted.1.2 previous inserted.2 capCall
      refine ⟨(congrArg peer.PublishedPeer.encoded same).trans retained.2.2.2.2.1,
        server, storedPeer, ?_, ?_, kernel.trans retained.2.2.2.1⟩
      · rw [state]; exact found
      · rw [same]; exact stored

/-- One supported source completion retains the identical five-cut record trace, published response and installed postkernel. -/
theorem completion_receipt (sharedTag : RootOutput) (hmac : HmacSha512)
    (control : pqxdh.ServerState) (initial : registration.ServerInitialKdf)
    (published : peer.PublishedPeer (alloc.vec.Vec U8))
    (before after : RegistrationServerRootCompiler.Local n) (previous next : Unit)
    (supported : ((.ok (.Ok published), after), next) ∈ support
      (((RegistrationNativePlatformSourceBuild.finishSource coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire)
        (RegistrationNativePlatformSourceSeal.sealing coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) keyView () allocation)
        (RegistrationNativePlatformSourceSeal.hash coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) erased)
        owned helper (RegistrationNativePlatformConcreteSource.writer reservePackets) control initial).run before).run previous)) :
    ∃ hashed current platform response server storedPeer,
      Nonempty (RegistrationNativePlatformRecordTrace.Trace
        (fun query => RegistrationNativePlatformSourceSealTrace.joint (RegistrationNativePlatformServerCompletion.records coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) query))
        (fun request => RegistrationNativePlatformSourceSealTrace.joint (RegistrationNativePlatformSourceSeal.sealing coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) keyView () allocation request))
        (fun transcript => RegistrationNativePlatformSourceSealTrace.joint (RegistrationNativePlatformSourceSeal.hash coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) erased transcript))
        (fun request => RegistrationNativePlatformSourceSealTrace.joint (RegistrationNativePlatformSourceBuild.write helper request))
        initial hashed (before, previous) (current, platform)) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields hashed response ∧
      RegistrationNativeWire.readResponse wire (TranscriptAuthParts.absSlice published.encoded) = some (RegistrationNativeWire.responsePacket response) ∧
      current.world.1.primitive.2 ≤ after.world.1.primitive.2 ∧
      after.world.1.server = some server ∧ server.records.server.peers published.key_id = some storedPeer ∧
      storedPeer.kernel = hashed.kernel := by
  obtain ⟨hashed, current, platform, _recorded, trace, continued⟩ := RegistrationNativePlatformSourceBuildCut.successful
    coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) keyView () allocation erased
    owned helper (RegistrationNativePlatformConcreteSource.writer reservePackets) control initial published before after previous next supported
  have extension := RegistrationNativePlatformSourceFrames.afterRecord_cache coins owned
    (RegistrationNativePlatformConcreteSource.writer reservePackets) control hashed current platform (.ok (.Ok published), after) next continued
  simp only [RegistrationNativePlatformSourceBuildCut.afterRecord, StateT.run_bind, mem_support_bind_iff] at continued
  obtain ⟨publication, publishedAt, installed⟩ := continued
  cases reply : publication.1.1 with
  | fail error | div =>
    simp only [reply, RegistrationNativePlatformServerCompletion.continueResult, StateT.run_pure, mem_support_pure_iff] at installed
    cases installed
  | ok optional => cases optional with
    | Err prior =>
      simp only [reply, RegistrationNativePlatformServerCompletion.continueResult, StateT.run_pure, mem_support_pure_iff] at installed
      cases installed
    | Ok pending =>
      have original : ((.ok (.Ok pending), publication.1.2), publication.2) ∈ support
          (((RegistrationNativePlatformServerPublication.program (RegistrationNativePlatformServerCompletion.outgoing coins owned)
            (RegistrationNativePlatformSourceBuild.encode (RegistrationNativePlatformConcreteSource.writer reservePackets)) hashed).run current).run platform) := by
        have same : ((.ok (.Ok pending), publication.1.2), publication.2) = publication := by rw [← reply]
        exact same.symm ▸ publishedAt
      obtain ⟨response, _encoded, fields, decoded⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.source_program
        reservePackets (RegistrationNativePlatformServerCompletion.outgoing coins owned) hashed pending current publication.1.2 platform publication.2 original
      have packed : (.ok (.Ok pending), (publication.1.2, publication.2)) ∈ support
          ((RegistrationNativePlatformPackedState.pack (RegistrationNativePlatformServerPublication.program
            (RegistrationNativePlatformServerCompletion.outgoing coins owned)
            (RegistrationNativePlatformSourceBuild.encode (RegistrationNativePlatformConcreteSource.writer reservePackets)) hashed)).run (current, platform)) := by
        simp only [RegistrationNativePlatformPackedState.pack, StateT.run, support_map]
        exact ⟨((.ok (.Ok pending), publication.1.2), publication.2), original, rfl⟩
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack.program_pack] at packed
      have kernel := (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields.program_retains
        (fun query => RegistrationNativePlatformPackedState.pack (RegistrationNativePlatformServerCompletion.outgoing coins owned query))
        (fun view => RegistrationNativePlatformPackedState.pack (RegistrationNativePlatformSourceBuild.encode (RegistrationNativePlatformConcreteSource.writer reservePackets) view))
        hashed pending (current, platform) (publication.1.2, publication.2) packed).1
      obtain ⟨bytes, server, storedPeer, found, stored, installedKernel⟩ := install_contents control pending published
        publication.1.2 after publication.2 next
        (by simpa only [reply, RegistrationNativePlatformServerCompletion.continueResult] using installed)
      refine ⟨hashed, current, platform, response, server, storedPeer, trace, fields, ?_, extension, found, stored, installedKernel.trans kernel⟩
      change RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire _ = _
      rw [bytes]
      exact decoded

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem sdk_ad_cached (pending : registration.ServerAdHash)
    (before after : RegistrationServerFrontendCompiler.State n) (previous next : Unit)
    (initial : registration.ServerInitialKdf)
    (supported : ((.ok (.Ok initial), after), next) ∈ support
      (((RegistrationNativePlatformCompletionSdk.nativeAdHash coins pending).run before).run previous)) :
    ∃ digest : CtxRomAuth.CtxDigest,
      pending.resume (.Some (RegistrationAuthenticationShared.digestArray digest)) = .ok (.Ok initial) ∧
      after.world.world.1.primitive.2 ((), PqxdhRefinement.absBytes pending.input) = some digest := by
  simp only [RegistrationNativePlatformCompletionSdk.nativeAdHash, RegistrationNativePlatformServerSdk.adHash,
    RegistrationNativePlatformServerSdk.world, StateT.run, map_apply, support_map] at supported
  obtain ⟨inner, called, same⟩ := supported
  have value : inner.1.1 = .ok (.Ok initial) := congrArg (fun result => result.1.1) same
  have reached : ((.ok (.Ok initial), inner.1.2), inner.2) ∈ support
      (((RegistrationNativePlatformServerCompletion.adHash coins pending).run before.world).run previous) := by
    change inner ∈ support (((RegistrationNativePlatformServerCompletion.adHash coins pending).run before.world).run previous) at called
    simpa only [← value, Prod.eta] using called
  obtain ⟨digest, resumed, _extension, cached⟩ := RegistrationNativeAdHashCache.platform_ad_hash_cached
    coins pending before.world inner.1.2 previous inner.2 initial reached
  refine ⟨digest, resumed, ?_⟩
  have cacheEq : inner.1.2.world.1.primitive.2 = after.world.world.1.primitive.2 :=
    congrArg (fun result => result.1.2.world.world.1.primitive.2) same
  rw [← cacheEq]
  exact cached

/-- The literal source SDK Build cut, including all moved-token and AD states. -/
abbrev SourceCut (sharedTag : RootOutput) (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8))
    (assigned : U64) (encoded : alloc.vec.Vec U8) (before after : RegistrationServerFrontendCompiler.State n) (previous next : Unit) :=
  RegistrationNativePlatformSdkBuildCut.Cut
    (RegistrationNativePlatformCompletionSdk.nativeAdHash coins)
    (RegistrationNativePlatformSourceBuild.pin coins) (StateT.lift reservePeer)
    (RegistrationNativePlatformCompletionSdk.nativePresent coins)
    (RegistrationNativePlatformSourceBuild.finishSource coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire)
      (RegistrationNativePlatformSourceSeal.sealing coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) keyView () allocation)
      (RegistrationNativePlatformSourceSeal.hash coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) erased)
      owned helper (RegistrationNativePlatformConcreteSource.writer reservePackets))
    handle application assigned encoded before after previous next

/-- Source-only portion of the fixture receipt, derived from the same literal Build call. -/
structure SourceReceipt (sharedTag : RootOutput) (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8))
    (assigned : U64) (raw : Pqxdh.Bytes) (before after : Native) (previous next : Unit) where
  vector : alloc.vec.Vec U8
  bytes : raw = TranscriptAuthParts.absSlice vector
  cut : SourceCut sharedTag hmac handle application assigned vector before.server after.server previous next
  row : before.server.sessions[handle]? = some (some cut.token)
  hashed : registration.ServerResponseHash
  current : RegistrationServerRootCompiler.Local n
  platform : Unit
  response : registration.SignedResponseView
  digest : CtxRomAuth.CtxDigest
  server : PqxdhRecordLiftWorld.Server
  storedPeer : RawCtxServerRouting.Peer (Std.Array U8 151#usize)
  trace : RegistrationNativePlatformRecordTrace.Trace
    (fun query => RegistrationNativePlatformSourceSealTrace.joint (RegistrationNativePlatformServerCompletion.records coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) query))
    (fun request => RegistrationNativePlatformSourceSealTrace.joint (RegistrationNativePlatformSourceSeal.sealing coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) keyView () allocation request))
    (fun transcript => RegistrationNativePlatformSourceSealTrace.joint (RegistrationNativePlatformSourceSeal.hash coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) erased transcript))
    (fun request => RegistrationNativePlatformSourceSealTrace.joint (RegistrationNativePlatformSourceBuild.write helper request))
    cut.initial hashed (cut.reserved.world, cut.reservePlatform) (current, platform)
  fields : RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields hashed response
  decoded : RegistrationNativeWire.readResponse wire raw = some (RegistrationNativeWire.responsePacket response)
  selected : registration.begin_server_completion cut.current.control cut.pinned
    (if cut.occupied then .Occupied else .Available) cut.token.agreement cut.plaintext = .ok (.Ok cut.pendingAd)
  resumed : cut.pendingAd.resume (.Some (RegistrationAuthenticationShared.digestArray digest)) = .ok (.Ok cut.initial)
  cached : cacheOf after ((), PqxdhRefinement.absBytes cut.pendingAd.input) = some digest
  cacheExtension : current.world.1.primitive.2 ≤ cacheOf after
  installed : after.server.world.world.1.server = some server
  peerFound : server.records.server.peers assigned = some storedPeer
  kernel : storedPeer.kernel = hashed.kernel

/-- Actual supported typed Build success derives its coupled SDK, hash, record, publication and installation receipt. -/
theorem source_receipt (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (handle : Nat) (application : Option (Slice U8)) (assigned : U64) (raw : Pqxdh.Bytes)
    (before after : Native) (previous next : Unit)
    (supported : ((.ok (some (assigned, raw)), after), next) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.build handle application))).run before).run previous)) :
    Nonempty (SourceReceipt sharedTag hmac handle application assigned raw before after previous next) := by
  obtain ⟨vector, bytes, called⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildSource.operation
    sharedTag hmac created handle application assigned raw before after previous next supported
  obtain ⟨cut⟩ := RegistrationNativePlatformSdkBuildCut.build
    (RegistrationNativePlatformCompletionSdk.nativeAdHash coins)
    (RegistrationNativePlatformSourceBuild.pin coins) (StateT.lift reservePeer)
    (RegistrationNativePlatformCompletionSdk.nativePresent coins)
    (RegistrationNativePlatformSourceBuild.finishSource coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire)
      (RegistrationNativePlatformSourceSeal.sealing coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) keyView () allocation)
      (RegistrationNativePlatformSourceSeal.hash coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) erased)
      owned helper (RegistrationNativePlatformConcreteSource.writer reservePackets))
    handle application assigned vector before.server after.server previous next called
  obtain ⟨hashed, current, platform, response, server, storedPeer, ⟨trace⟩, fields, decoded, extension, installed, peerFound, kernel⟩ :=
    completion_receipt sharedTag hmac cut.current.control cut.initial cut.published
      cut.reserved.world cut.completed cut.reservePlatform next cut.finishCalled
  obtain ⟨controlEq, pinEq, tokenEq, applicationEq⟩ := RegistrationNativeServerBindingReceipt.lookup_fields
    cut.current.control cut.pinned cut.token cut.plaintext cut.lookup cut.lookupStarted
  have selected := cut.occupancyResumed
  rw [PeerOwnership.completion_lookup_resume] at selected
  simp only [controlEq, pinEq, tokenEq, applicationEq] at selected
  obtain ⟨digest, resumed, cached⟩ := sdk_ad_cached cut.pendingAd cut.located cut.hashed
    cut.lookupPlatform cut.hashPlatform cut.initial cut.adHashCalled
  have reserved := RegistrationNativePlatformBuildCache.reserve (n := n) reservePeer cut.hashed cut.hashPlatform
    ((true, cut.reserved), cut.reservePlatform) cut.reserveCalled
  have finished := RegistrationNativePlatformSourceFrames.finish_cache coins (setup sharedTag hmac)
    (RegistrationNativeWire.ledgerCodec wire) keyView () allocation erased owned helper
    (RegistrationNativePlatformConcreteSource.writer reservePackets) cut.current.control cut.initial
    cut.reserved.world cut.reservePlatform (.ok (.Ok cut.published), cut.completed) next cut.finishCalled
  have adCache : cacheOf after ((), PqxdhRefinement.absBytes cut.pendingAd.input) = some digest := by
    change after.server.world.world.1.primitive.2 _ = _
    have cacheEq : after.server.world.world.1.primitive.2 = cut.completed.world.1.primitive.2 :=
      congrArg (fun state => state.world.world.1.primitive.2) cut.afterExact
    rw [cacheEq]
    exact finished (reserved cached)
  have row : before.server.sessions[handle]? = some (some cut.token) := by
    have taken := cut.tokenTaken
    cases slot : before.server.sessions[handle]? with
    | none => simp [RegistrationServerSdkSource.take, slot] at taken
    | some optional => cases optional with
      | none => simp [RegistrationServerSdkSource.take, slot] at taken
      | some token =>
        have same := congrArg Prod.fst taken
        simp only [RegistrationServerSdkSource.take, slot, Option.some.injEq] at same
        rw [same]
  refine ⟨⟨vector, bytes, cut, row, hashed, current, platform, response, digest, server, storedPeer,
    trace, fields, ?_, selected, resumed, adCache, ?_, ?_, ?_, kernel⟩⟩
  · change RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire raw = _
    rw [bytes, ← cut.encodedExact]
    exact decoded
  · change current.world.1.primitive.2 ≤ after.server.world.world.1.primitive.2
    rw [cut.afterExact]
    exact extension
  · rw [cut.afterExact]
    exact installed
  · simpa only [cut.assignedExact] using peerFound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.bundle_init_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.bundle_init_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.accept_init_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.accept_init_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.completion_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.completion_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.SourceCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.SourceCut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.SourceReceipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.SourceReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.source_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.source_receipt
