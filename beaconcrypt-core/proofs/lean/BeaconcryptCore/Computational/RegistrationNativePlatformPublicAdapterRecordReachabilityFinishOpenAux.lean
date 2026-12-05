-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformAdAgreement
import BeaconcryptCore.Computational.RegistrationNativeInitializerAgreement
import BeaconcryptCore.Computational.RegistrationNativeRecordHashReceipt
import BeaconcryptCore.Computational.RegistrationNativeRecordJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOneOpen
import BeaconcryptCore.Computational.PqxdhServerAuthNegativeControl
import BeaconcryptCore.Computational.RegistrationBoundSource

/-! The reached fixture receipt gives direct complete Init fields and actual Server AD cache entries. The real Beacon response controller therefore selects the identical transcript hash and AD through cache functionality, without a hash-collision condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt (BuildReceipt)
open RegistrationNativeMldsaShared (Local lower project)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
variable {n : Nat}
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Native" => RegistrationNativeExperiment.State n Unit control
local notation "Created" => PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
local notation "Response" => PqxdhServerRegistrationPublication.Response
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

/-- Actual response authentication and the reached Build receipt complete exactly the same session transcript and record AD. -/
theorem ad_agreement (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option Response × Ledger) × Native) × Unit)
    (receipt : BuildReceipt sharedTag hmac created reached)
    (before after : Local n Unit control) (authenticated : registration.AuthenticatedResponse)
    (supported : (.ok (.Ok authenticated), after) ∈ support
      ((lower (setup sharedTag hmac) checks (representation sharedTag hmac) created
        (simulateQ (RegistrationNativeBeaconFrontend.authentication (setup sharedTag hmac) control)
          (RegistrationResponseExecutor.begin receipt.pending (.Some (RegistrationNativeWire.responsePacket receipt.response))))).run before))
    (extension : RegistrationNativeWorldCache.cache reached.1.2 ≤ (project after).2) :
    receipt.initial.binding.session_transcript_hash = authenticated.binding.session_transcript_hash ∧
      receipt.initial.binding.associated_data = authenticated.binding.associated_data := by
  have input := RegistrationAd.server_ad_selected_input receipt.current receipt.pin receipt.availability
    receipt.token.agreement receipt.application receipt.pendingAd receipt.adStarted
  obtain ⟨_completed, _completedAt, _binding, _consistent, initialCandidate⟩ :=
    RegistrationAd.server_ad_resume_binding receipt.pendingAd
      (RegistrationAuthenticationShared.digestArray receipt.adDigest) receipt.initial receipt.adResumed
  have recordCandidate := (RegistrationNativeServerContents.path_contents receipt.initial receipt.hashed receipt.trace.path).2.1
  have candidate : receipt.hashed.candidate = receipt.pendingAd.candidate := recordCandidate.trans initialCandidate
  have fields : RegistrationAd.serverView receipt.pendingAd.candidate =
      RegistrationAd.responseView (RegistrationNativeWire.responsePacket receipt.response).public := by
    rw [← candidate]
    rcases receipt.fields with ⟨identity, ephemeral, kem, keyId, _application⟩
    simp only [RegistrationAd.serverView, RegistrationAd.responseView, RegistrationNativeWire.responsePacket]
    rw [← identity, ← ephemeral, ← kem, ← keyId]
  obtain ⟨_signatureDigest, adDigest, same, _verified, _history, _growth, _signatureCached, cached⟩ :=
    RegistrationNativeResponseAuthentication.accepted_ad_receipt (setup sharedTag hmac) checks
      (representation sharedTag hmac) created wire receipt.pending (RegistrationNativeWire.responsePacket receipt.response)
      before after authenticated supported
  rw [same]
  exact RegistrationAdHashAgreement.accepted_response_agreement (project after).2 receipt.pendingAd receipt.pending
    (RegistrationNativeWire.responsePacket receipt.response) receipt.pendingFields fields input
    receipt.adDigest adDigest (extension receipt.adCached) cached receipt.initial receipt.adResumed

private theorem joint_support {S A : Type} (work : StateT S (StateT Unit ProbComp) A)
    (before after : S × Unit) (value : A)
    (supported : (value, after) ∈ support ((RegistrationNativePlatformSourceSealTrace.joint work).run before)) :
    ((value, after.1), after.2) ∈ support ((work.run before.1).run before.2) := by
  simp only [RegistrationNativePlatformSourceSealTrace.joint, StateT.run, support_map] at supported
  obtain ⟨inner, called, same⟩ := supported
  have exactInner : inner = ((value, after.1), after.2) :=
    congrArg (fun result => ((result.1, result.2.1), result.2.2)) same
  exact exactInner ▸ called

/-- The retained actual initial-KDF cut contains exactly the fixed source reply used by both roles. -/
theorem initial_reply (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option Response × Ledger) × Native) × Unit)
    (receipt : BuildReceipt sharedTag hmac created reached) :
    receipt.trace.initialReply = .Some (RawCtxSourceHkdf.initialResponse (setup sharedTag hmac).source.crypto receipt.trace.initialRequest) := by
  have called := joint_support _ receipt.beforeRecord receipt.trace.first receipt.trace.initialReply receipt.trace.initialCalled
  have initial : (RegistrationNativePlatformServerCompletion.records (RegistrationNativePlatformMldsaProgram.coins (Platform := Unit))
      (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) (.initialKdf receipt.trace.initialRequest)).run receipt.beforeRecord.1 =
      pure (.Some (RawCtxSourceHkdf.initialResponse (setup sharedTag hmac).source.crypto receipt.trace.initialRequest),
        {receipt.beforeRecord.1 with recordRequests := receipt.beforeRecord.1.recordRequests ++ [.initialKdf]}) := rfl
  rw [initial] at called
  simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at called
  exact called.1.1

/-- The same retained ratchet cut uses the source full76 reply, rather than an independent message material. -/
theorem ratchet_reply (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option Response × Ledger) × Native) × Unit)
    (receipt : BuildReceipt sharedTag hmac created reached) :
    receipt.trace.ratchetReply = .Some (RawCtxSourceHkdf.response (setup sharedTag hmac).source.crypto receipt.trace.ratchetRequest) := by
  have called := joint_support _ receipt.trace.first receipt.trace.second receipt.trace.ratchetReply receipt.trace.ratchetCalled
  have source : ∃ after, (RegistrationNativePlatformServerCompletion.records (RegistrationNativePlatformMldsaProgram.coins (Platform := Unit))
      (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) (.ratchetKdf receipt.trace.ratchetRequest)).run receipt.trace.first.1 =
      pure (.Some (RawCtxSourceHkdf.response (setup sharedTag hmac).source.crypto receipt.trace.ratchetRequest), after) := ⟨_, rfl⟩
  obtain ⟨after, exactSource⟩ := source
  rw [exactSource] at called
  simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at called
  exact called.1.1

private theorem write_cache (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option Response × Ledger) × Native) × Unit)
    (receipt : BuildReceipt sharedTag hmac created reached) :
    receipt.afterRecord.1.world.1.primitive.2 = receipt.trace.fourth.1.world.1.primitive.2 := by
  have called := joint_support _ receipt.trace.fourth receipt.afterRecord (RustM.ok receipt.trace.writeReply) receipt.trace.writeCalled
  rw [RegistrationNativePlatformSourceBuild.write_run] at called
  simp only [StateT.run_map, support_map] at called
  obtain ⟨inner, _written, same⟩ := called
  exact (congrArg (fun result => result.1.2.world.1.primitive.2) same).symm

/-- The source record's actual commitment digest remains cached in the reached honest prefix. -/
theorem commitment_cached (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option Response × Ledger) × Native) × Unit)
    (receipt : BuildReceipt sharedTag hmac created reached) :
    ∃ digest : CtxRomAuth.CtxDigest,
      receipt.trace.digestReply = .Some (RegistrationAuthenticationShared.digestArray digest) ∧
      RegistrationNativeWorldCache.cache reached.1.2 ((), PqxdhRefinement.absBytes receipt.trace.transcript.bytes) = some digest := by
  have called := joint_support _ receipt.trace.third receipt.trace.fourth
    (RustM.ok (receipt.trace.digestReply, receipt.trace.erased)) receipt.trace.hashCalled
  simp only [RegistrationNativePlatformSourceSeal.hash, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq, RustM.ok.injEq] at called
  obtain ⟨middle, hashed, ⟨⟨reply, _erased⟩, state⟩, _platform⟩ := called
  have exactInner : middle = ((receipt.trace.digestReply, receipt.trace.fourth.1), receipt.trace.fourth.2) :=
    Prod.ext (Prod.ext reply.symm state.symm) (Subsingleton.elim _ _)
  have actual := RegistrationNativePlatformHashReceipt.native_support
    (RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)) _
    (receipt.trace.digestReply, receipt.trace.fourth.1) receipt.trace.third.2 receipt.trace.fourth.2
    (exactInner ▸ hashed)
  obtain ⟨digest, same, _growth, cached⟩ := RegistrationNativeRecordHashReceipt.world
    (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) receipt.trace.transcript
    receipt.trace.third.1 receipt.trace.fourth.1 receipt.trace.digestReply actual
  refine ⟨digest, same, receipt.recordCache ?_⟩
  rw [write_cache sharedTag hmac created reached receipt]
  exact cached

/-- The actual ratchet reply is the first full76 component of the same root-derived bound108 entry. -/
theorem source_ratchet_reply (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option Response × Ledger) × Native) × Unit)
    (receipt : BuildReceipt sharedTag hmac created reached) :
    receipt.trace.ratchetReply = .Some (RawCtxKdfRequestTable.fullResponse
      (PqxdhServerAuthKeySchedule.fromRoot (setup sharedTag hmac).source
        (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)).1) := by
  let source := (setup sharedTag hmac).source
  let root := RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes
  let left := PqxdhSecretInputKdf.first32 (PqxdhServerAuthKeySchedule.initializer source root)
  let right := RawCtxSelectedInitialSecond.secondChain (PqxdhServerAuthKeySchedule.initializer source root)
  have role := RegistrationSeedKernel.server_pending receipt.current receipt.pin receipt.availability
    receipt.token.agreement receipt.application receipt.initial receipt.started
  have rootArray : PqxdhRootTableInitialization.rootArray root = receipt.token.agreement.root.bytes :=
    RegistrationBoundSource.root_value_array _
  rw [← rootArray] at role
  have requested : receipt.initial.request = .ok ⟨PqxdhRootTableInitialization.rootArray root, ratchet.INITIAL_RATCHET_INFO⟩ := by
    simp only [registration.ServerInitialKdf.request, role, PqxdhInitialRatchetComplementarity.serverPending,
      pqxdh.concrete.InitialRatchetKdfPending.impl.request]
  have request : receipt.trace.initialRequest = ⟨PqxdhRootTableInitialization.rootArray root, ratchet.INITIAL_RATCHET_INFO⟩ :=
    RustM.ok.inj (receipt.trace.initialRequested.symm.trans requested)
  have firstReply : receipt.trace.initialReply = .Some (RawCtxSelectedInitialConstructor.response64 (left ++ right)) := by
    rw [initial_reply sharedTag hmac created reached receipt, request, RegistrationBoundSource.initial_response]
  obtain ⟨next, nextResumed, nextRequested⟩ := RegistrationBoundSource.next_request receipt.initial
    (PqxdhRootTableInitialization.rootArray root) role left right
  have nextEq : next = receipt.trace.ratchet := by
    have actual := receipt.trace.initialResumed
    rw [firstReply] at actual
    simpa only [RustM.ok.injEq, core.result.Result.Ok.injEq] using nextResumed.symm.trans actual
  have ratchetRequest : receipt.trace.ratchetRequest = ⟨PqxdhRootTableInitialization.rootArray left, ratchet.SYM_RATCHET_INFO⟩ := by
    apply RustM.ok.inj
    exact receipt.trace.ratchetRequested.symm.trans (nextEq ▸ nextRequested)
  rw [ratchet_reply sharedTag hmac created reached receipt, ratchetRequest, RegistrationBoundSource.ratchet_response]
  rfl

private theorem trace_aead_kernel (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option Response × Ledger) × Native) × Unit)
    (receipt : BuildReceipt sharedTag hmac created reached) :
    receipt.hashed.kernel = receipt.trace.aead.pending.seal.advanced := by
  cases response : receipt.trace.aeadReply with
  | none =>
    have actual := receipt.trace.aeadResumed
    simp [response, registration.ServerRecordAead.resume, RecordEffects.seal_aead_missing_exact,
      pqxdh.server_abort_candidate] at actual
  | some pair =>
    obtain ⟨body, tag⟩ := pair
    obtain ⟨nextCommitment, resumed, _state, sealEq, _body, _tag, _transcript⟩ :=
      RegistrationRecords.server_aead_reply_refines receipt.trace.aead body tag
    have commitmentEq : nextCommitment = receipt.trace.commitmentState := by
      have actual := receipt.trace.aeadResumed
      rw [response] at actual
      simpa only [RustM.ok.injEq, core.result.Result.Ok.injEq] using resumed.symm.trans actual
    rw [commitmentEq] at sealEq
    obtain ⟨digest, digestReply, _cached⟩ := commitment_cached sharedTag hmac created reached receipt
    obtain ⟨nextWrite, written, _state, writeSeal, _body, _tag, _digest⟩ :=
      RegistrationRecords.server_commitment_reply_refines receipt.trace.commitmentState
        (RegistrationAuthenticationShared.digestArray digest)
    have writeEq : nextWrite = receipt.trace.writer := by
      have actual := receipt.trace.hashResumed
      rw [digestReply] at actual
      simpa only [RustM.ok.injEq, core.result.Result.Ok.injEq] using written.symm.trans actual
    rw [writeEq] at writeSeal
    obtain ⟨result, completed, retained⟩ := RegistrationPublication.server_seal_retention_refines
      receipt.trace.writer receipt.trace.writeReply
    have resultEq : result = .Ok receipt.hashed := RustM.ok.inj (completed.symm.trans receipt.trace.writeResumed)
    rw [resultEq] at retained
    exact retained.2.2.1.trans (congrArg (fun selected => selected.advanced) (writeSeal.trans sealEq))

private theorem source_initial_word (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option Response × Ledger) × Native) × Unit)
    (receipt : BuildReceipt sharedTag hmac created reached) :
    receipt.trace.initialReply = .Some (RawCtxSelectedInitialConstructor.response64
      (PqxdhSecretInputKdf.first32 (PqxdhServerAuthKeySchedule.initializer (setup sharedTag hmac).source
        (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)) ++
      RawCtxSelectedInitialSecond.secondChain (PqxdhServerAuthKeySchedule.initializer (setup sharedTag hmac).source
        (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)))) := by
  have role := RegistrationSeedKernel.server_pending receipt.current receipt.pin receipt.availability
    receipt.token.agreement receipt.application receipt.initial receipt.started
  have requested : receipt.initial.request = .ok ⟨receipt.token.agreement.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩ := by
    simp only [registration.ServerInitialKdf.request, role, PqxdhInitialRatchetComplementarity.serverPending,
      pqxdh.concrete.InitialRatchetKdfPending.impl.request]
  have exactRequest : receipt.trace.initialRequest = ⟨receipt.token.agreement.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩ :=
    RustM.ok.inj (receipt.trace.initialRequested.symm.trans requested)
  have actual := initial_reply sharedTag hmac created reached receipt
  rw [exactRequest, ← RegistrationBoundSource.root_value_array receipt.token.agreement.root.bytes,
    RegistrationBoundSource.initial_response] at actual
  exact actual

/-- The actually installed Server postkernel is the source-derived sequence-one seed constructor. -/
theorem server_kernel (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option Response × Ledger) × Native) × Unit)
    (receipt : BuildReceipt sharedTag hmac created reached) :
    receipt.hashed.kernel = PqxdhRecordLiftWorld.kernel .server
      (PqxdhOrderedChainHybrids.nextChain (PqxdhServerAuthKeySchedule.fromRoot (setup sharedTag hmac).source
        (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)).1,
      (PqxdhServerAuthKeySchedule.fromRoot (setup sharedTag hmac).source
        (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)).2) := by
  let root := RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes
  let left := PqxdhSecretInputKdf.first32 (PqxdhServerAuthKeySchedule.initializer (setup sharedTag hmac).source root)
  let right := RawCtxSelectedInitialSecond.secondChain (PqxdhServerAuthKeySchedule.initializer (setup sharedTag hmac).source root)
  let word := PqxdhServerAuthKeySchedule.step (setup sharedTag hmac).source left
  obtain ⟨next, selected, first, second, kernel⟩ := RegistrationSeedKernel.server_seed
    receipt.current receipt.pin receipt.availability receipt.token.agreement receipt.application
      receipt.initial receipt.started left right word
  have actualFirst := receipt.trace.initialResumed
  rw [source_initial_word sharedTag hmac created reached receipt] at actualFirst
  have nextEq : next = receipt.trace.ratchet := by
    simpa only [RustM.ok.injEq, core.result.Result.Ok.injEq] using first.symm.trans actualFirst
  rw [nextEq] at second
  have actualSecond := receipt.trace.ratchetResumed
  rw [source_ratchet_reply sharedTag hmac created reached receipt] at actualSecond
  have selectedEq : selected = receipt.trace.aead := by
    simpa only [RustM.ok.injEq, core.result.Result.Ok.injEq] using second.symm.trans actualSecond
  rw [selectedEq] at kernel
  have world := PqxdhRecordLiftWorld.kernel_exact .server (PqxdhOrderedChainHybrids.nextChain word, right)
  change PqxdhRecordLiftSeed.serverKernel _ = .ok _ at world
  have consumed : receipt.trace.aead.pending.seal.advanced =
      PqxdhRecordLiftWorld.kernel .server (PqxdhOrderedChainHybrids.nextChain word, right) :=
    RustM.ok.inj (kernel.symm.trans world)
  exact (trace_aead_kernel sharedTag hmac created reached receipt).trans consumed

private theorem aead_context (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option Response × Ledger) × Native) × Unit)
    (receipt : BuildReceipt sharedTag hmac created reached) :
    ∃ bound : pqxdh.RegistrationKeyIdBinding,
      PqxdhRefinement.absBytes bound.bytes = Pqxdh.LE64 receipt.initial.candidate.key_id.val ∧
      receipt.trace.aead.state = ⟨receipt.initial.candidate, receipt.initial.binding, receipt.initial.application⟩ ∧
      receipt.trace.aead.pending.seal.context = RegistrationRecords.serverRecordContext receipt.initial bound ∧
      receipt.trace.aead.pending.seal.sequence.val = 1 := by
  obtain ⟨kernel, bound, next, _kernel, _bound, bytes, resumed, state, _entry, context,
      sequence, _request, _input, _info⟩ := RegistrationRecords.server_kdf_prefix_refines
    receipt.initial (RawCtxSourceHkdf.initialResponse (setup sharedTag hmac).source.crypto receipt.trace.initialRequest)
  have nextEq : next = receipt.trace.ratchet := by
    have actual := receipt.trace.initialResumed
    rw [initial_reply sharedTag hmac created reached receipt] at actual
    simpa only [RustM.ok.injEq, core.result.Result.Ok.injEq] using resumed.symm.trans actual
  rw [nextEq] at state context sequence
  obtain ⟨selected, resumed, retained, selectedContext, selectedSequence, _control⟩ :=
    RegistrationRecords.server_step_kdf_refines receipt.trace.ratchet
      (RawCtxSourceHkdf.response (setup sharedTag hmac).source.crypto receipt.trace.ratchetRequest)
  have selectedEq : selected = receipt.trace.aead := by
    have actual := receipt.trace.ratchetResumed
    rw [ratchet_reply sharedTag hmac created reached receipt] at actual
    simpa only [RustM.ok.injEq, core.result.Result.Ok.injEq] using resumed.symm.trans actual
  rw [selectedEq] at retained selectedContext selectedSequence
  exact ⟨bound, bytes, retained.trans state, selectedContext.trans context,
    (congrArg (fun value : U64 => value.val) selectedSequence).trans sequence⟩

private theorem aead_material (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option Response × Ledger) × Native) × Unit)
    (receipt : BuildReceipt sharedTag hmac created reached) :
    receipt.trace.aead.pending.seal.material = RawCtxFreshChainCut.concreteMaterial
      (PqxdhOrderedChainHybrids.material (PqxdhServerAuthKeySchedule.fromRoot (setup sharedTag hmac).source
        (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)).1) := by
  let output := (PqxdhServerAuthKeySchedule.fromRoot (setup sharedTag hmac).source
    (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)).1
  have resumed := receipt.trace.ratchetResumed
  rw [source_ratchet_reply sharedTag hmac created reached receipt] at resumed
  have source := RawCtxSourceSend.resumeSend_exact receipt.trace.ratchet.pending.pending
    (RawCtxKdfRequestTable.fullResponse output)
  have selected : receipt.trace.aead.pending.seal = RawCtxSourceSend.resumeSend receipt.trace.ratchet.pending.pending
      (RawCtxKdfRequestTable.fullResponse output) := by
    have actual : receipt.trace.ratchet.resume (.Some (RawCtxKdfRequestTable.fullResponse output)) =
        .ok (.Ok ⟨receipt.trace.ratchet.state, ⟨RawCtxSourceSend.resumeSend receipt.trace.ratchet.pending.pending
          (RawCtxKdfRequestTable.fullResponse output)⟩⟩) := by
      simp only [registration.ServerInitialSeal.resume, record_effects.RecordSendKdf.resume, source, bind_tc_ok]
    exact congrArg (fun selected : registration.ServerRecordAead => selected.pending.seal)
      (core.result.Result.Ok.inj (RustM.ok.inj (resumed.symm.trans actual)))
  obtain ⟨stepped, decoded, fields⟩ := RawCtxSourceSend.resumeSend_fields receipt.trace.ratchet.pending.pending
    (RawCtxKdfRequestTable.fullResponse output)
  have stepEq := RustM.ok.inj (decoded.symm.trans (PqxdhRecordLiftSeed.response_step output))
  rw [selected, fields, stepEq]

/-- The actual source trace publishes its exact prefixed plaintext, detached tag and cached commitment. -/
theorem record_bytes (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option Response × Ledger) × Native) × Unit)
    (receipt : BuildReceipt sharedTag hmac created reached) :
    ∃ (header : Std.Array U8 8#usize) (plaintext : Slice U8) (digest : CtxRomAuth.CtxDigest),
      PqxdhRefinement.absBytes header = Pqxdh.LE64 receipt.initial.candidate.key_id.val ∧
      plaintext.val = header.val ++ receipt.initial.application.val ∧ plaintext.val.length = 9 ∧
      receipt.hashed.ciphertext.val = plaintext.val ++ (Std.Array.repeat 16#usize 0#u8).val ++
        (RegistrationAuthenticationShared.digestArray digest).val ∧
      RegistrationNativeWorldCache.cache reached.1.2 ((), Pqxdh.ctxPreimage
        (PqxdhRefinement.absBytes receipt.trace.aead.pending.seal.material.key.bytes,
          PqxdhRefinement.absBytes receipt.trace.aead.pending.seal.material.nonce.bytes)
        ⟨PqxdhRefinement.absBytes receipt.initial.binding.associated_data, 1,
          receipt.initial.candidate.server_identity_key_id.val⟩
        (PqxdhRefinement.absBytes (Std.Array.repeat 16#usize 0#u8))) = some digest := by
  obtain ⟨bound, boundBytes, _state, context, sequence⟩ := aead_context sharedTag hmac created reached receipt
  obtain ⟨_pin, _digest, _binding, _completed, _same, application, _root⟩ :=
    RegistrationNativeServerBindingReceipt.initial_root receipt.current receipt.pin receipt.availability
      receipt.token.agreement receipt.application receipt.initial receipt.started
  have one : receipt.initial.application.val.length = 1 := by
    rw [application, receipt.payload]
    exact RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload_length
  let plaintext := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined
    bound.bytes receipt.initial.application one
  have nine : plaintext.val.length = 9 := by
    simp only [plaintext, RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.joined,
      List.length_append, bound.bytes.property, one]
    rfl
  have request : receipt.trace.aeadRequest = ⟨receipt.trace.aead.pending.seal.material.key.bytes,
      receipt.trace.aead.pending.seal.material.nonce.bytes, receipt.initial.binding.associated_data,
      .Prefixed bound.bytes receipt.initial.application⟩ := by
    apply RustM.ok.inj
    rw [← receipt.trace.aeadRequested]
    simp only [registration.ServerRecordAead.request, record_effects.SealAead.request,
      ratchet.concrete.SendSeal.impl.material, ratchet.concrete.SendSeal.impl.context,
      ratchet.RatchetMaterial.impl.key, ratchet.RatchetMaterial.impl.nonce,
      ratchet.RatchetKey.as_bytes, ratchet.RatchetNonce.as_bytes,
      record_effects.SealFrameContext.plaintext_request, bind_tc_ok, context,
      RegistrationRecords.serverRecordContext]
  have called := joint_support _ receipt.trace.second receipt.trace.third
    (RustM.ok receipt.trace.aeadReply) receipt.trace.aeadCalled
  rw [request] at called
  have reply := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.source_prefixed hmac
    (RegistrationNativeWire.ledgerCodec wire) receipt.trace.aead.pending.seal.material.key.bytes
    receipt.trace.aead.pending.seal.material.nonce.bytes receipt.initial.binding.associated_data
    bound.bytes receipt.initial.application one receipt.trace.second.1 receipt.trace.second.2
    ((.ok receipt.trace.aeadReply, receipt.trace.third.1), receipt.trace.third.2) called
  have aeadReply : receipt.trace.aeadReply = .Some (plaintext, Std.Array.repeat 16#usize 0#u8) := RustM.ok.inj reply
  obtain ⟨commitmentState, resumed, _state, _sealEq, body, tag, transcript⟩ :=
    RegistrationRecords.server_aead_reply_refines receipt.trace.aead plaintext (Std.Array.repeat 16#usize 0#u8)
  have commitmentEq : commitmentState = receipt.trace.commitmentState := by
    have actual := receipt.trace.aeadResumed
    rw [aeadReply] at actual
    simpa only [RustM.ok.injEq, core.result.Result.Ok.injEq] using resumed.symm.trans actual
  rw [commitmentEq] at body tag transcript
  obtain ⟨digest, digestReply, cached⟩ := commitment_cached sharedTag hmac created reached receipt
  obtain ⟨writer, resumed, _state, _sealEq, writeBody, writeTag, writeDigest⟩ :=
    RegistrationRecords.server_commitment_reply_refines receipt.trace.commitmentState
      (RegistrationAuthenticationShared.digestArray digest)
  have writerEq : writer = receipt.trace.writer := by
    have actual := receipt.trace.hashResumed
    rw [digestReply] at actual
    simpa only [RustM.ok.injEq, core.result.Result.Ok.injEq] using resumed.symm.trans actual
  rw [writerEq] at writeBody writeTag writeDigest
  have writeRequest : receipt.trace.writeRequest = .Raw (Std.Array.make 3#usize
      [plaintext, (Std.Array.repeat 16#usize 0#u8).to_slice,
        (RegistrationAuthenticationShared.digestArray digest).to_slice]) := by
    apply RustM.ok.inj
    rw [← receipt.trace.writeRequested]
    simp only [registration.ServerRecordWrite.request, record_effects.SealWrite.request,
      core.array.Array.as_slice, rust_primitives.slice.array_as_slice,
      ratchet.concrete.SendSeal.impl.context, bind_tc_ok]
    rw [writeBody, body, writeTag, tag, writeDigest]
    -- The same selected capability retains the initial raw frame context through both replies.
    have selectedSeal : receipt.trace.writer.pending.seal = receipt.trace.aead.pending.seal := by
      obtain ⟨_, resumed, _, sealEq, _, _, _⟩ := RegistrationRecords.server_commitment_reply_refines
        receipt.trace.commitmentState (RegistrationAuthenticationShared.digestArray digest)
      have actual := receipt.trace.hashResumed
      rw [digestReply] at actual
      have exactWriter := core.result.Result.Ok.inj (RustM.ok.inj (resumed.symm.trans actual))
      rw [← exactWriter, sealEq]
      obtain ⟨_, resumed, _, sealEq, _, _, _⟩ := RegistrationRecords.server_aead_reply_refines
        receipt.trace.aead plaintext (Std.Array.repeat 16#usize 0#u8)
      have actual := receipt.trace.aeadResumed
      rw [aeadReply] at actual
      have exactCommitment := core.result.Result.Ok.inj (RustM.ok.inj (resumed.symm.trans actual))
      rw [← exactCommitment, sealEq]
    rw [selectedSeal, context]
    rfl
  have written := joint_support _ receipt.trace.fourth receipt.afterRecord
    (RustM.ok receipt.trace.writeReply) receipt.trace.writeCalled
  rw [writeRequest, RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix.write_raw plaintext nine] at written
  simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq, RustM.ok.injEq] at written
  have writeReply := written.1.1
  obtain ⟨result, resumed, retained⟩ := RegistrationPublication.server_seal_retention_refines
    receipt.trace.writer receipt.trace.writeReply
  have resultEq : result = .Ok receipt.hashed := RustM.ok.inj (resumed.symm.trans receipt.trace.writeResumed)
  rw [resultEq] at retained
  have ciphertext : RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter.encoded plaintext nine
      (Std.Array.repeat 16#usize 0#u8) (RegistrationAuthenticationShared.digestArray digest) = receipt.hashed.ciphertext := by
    simpa only [core.option.Option.Some, Option.some.injEq] using writeReply.symm.trans retained.2.2.2.1
  have transcriptEq : PqxdhRefinement.absBytes receipt.trace.transcript.bytes = Pqxdh.ctxPreimage
      (PqxdhRefinement.absBytes receipt.trace.aead.pending.seal.material.key.bytes,
        PqxdhRefinement.absBytes receipt.trace.aead.pending.seal.material.nonce.bytes)
      ⟨PqxdhRefinement.absBytes receipt.initial.binding.associated_data, 1,
        receipt.initial.candidate.server_identity_key_id.val⟩
      (PqxdhRefinement.absBytes (Std.Array.repeat 16#usize 0#u8)) := by
    have actual := RustM.ok.inj receipt.trace.hashRequested
    rw [← actual, transcript, context, sequence]
    rfl
  exact ⟨bound.bytes, plaintext, digest, boundBytes, rfl, nine,
    congrArg (fun bytes : Slice U8 => bytes.val) ciphertext.symm, by rw [← transcriptEq]; exact cached⟩

private def recordProject (before : Local n Unit control) : RawCtxSharedPrimitive.SharedState Unit :=
  ((), (project before).2)

private theorem state_bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (state : S) :
    (work >>= next) state = (do let result ← work state; next result.1 result.2) := rfl
private theorem state_pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (state : S) : (pure value : StateT S m X) state = pure (value, state) := rfl
private theorem state_lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (state : S) : (StateT.lift work) state = (fun value => (value, state)) <$> work := by
  change (work >>= fun value => pure (value, state)) = _
  rw [bind_pure_comp]
private theorem state_map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (state : S) :
    (observe <$> work) state = Prod.map observe id <$> work state := StateT.run_map observe work state
private theorem state_modify_apply {S : Type} {m : Type → Type} [Monad m]
    (change : S → S) (state : S) : (modify change : StateT S m Unit) state = pure ((), change state) := rfl

private theorem record_query (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (query : RegistrationRecordPrimitives.Request) (before : Local n Unit control) :
    Prod.map id recordProject <$>
      (lower (setup sharedTag hmac) checks (representation sharedTag hmac) created
        (RegistrationNativeBeaconFrontend.record (setup sharedTag hmac) wire query)).run before =
      (RegistrationRecordPrimitives.implementation (setup sharedTag hmac).source (wire).frameWrite query).run
        (recordProject before) := by
  rw [RegistrationNativeRecordJournal.record_eq]
  cases query with
  | adHash request =>
    rw [RegistrationRecordPrimitives.ad_hash_exact]
    have same := congrArg (fun work => (fun result : CtxRomAuth.CtxDigest × RawCtxSharedPrimitive.SharedState Unit =>
      (core.option.Option.Some (RegistrationAuthenticationShared.digestArray result.1), ((), result.2.2))) <$> work)
      (RegistrationWorldAuthentication.hash_project
        (RegistrationInputs.hashBytes request) before.2.2.server.world.world.1)
    convert same using 1 <;> simp only [RegistrationNativeRecordJournal.unlogged, RegistrationNativeBeaconFrontend.updateEnv,
      RegistrationNativeBeaconFrontend.hash, RegistrationNativeBeaconFrontend.effect,
      lower, StateT.run, state_bind_apply, state_lift_apply, state_map_apply,
      state_modify_apply, simulateQ_map, simulateQ_spec_query,
      bind_pure_comp, RegistrationNativeExperiment.trusted, RegistrationNativeExperiment.world,
      RegistrationNativeExperiment.server, RegistrationWorldAuthentication.project,
      recordProject, project, Functor.map_map, Prod.map, id_eq, map_pure, pure_bind]; rfl
  | hash transcript =>
    rw [RegistrationRecordPrimitives.hash_exact]
    have same := congrArg (fun work => (fun result : CtxRomAuth.CtxDigest × RawCtxSharedPrimitive.SharedState Unit =>
      (core.option.Option.Some (RegistrationAuthenticationShared.digestArray result.1), ((), result.2.2))) <$> work)
      (RegistrationWorldAuthentication.hash_project
        (PqxdhRefinement.absBytes transcript.bytes) before.2.2.server.world.world.1)
    convert same using 1 <;> simp only [RegistrationNativeRecordJournal.unlogged, RegistrationNativeBeaconFrontend.updateEnv,
      RegistrationNativeBeaconFrontend.hash, RegistrationNativeBeaconFrontend.effect,
      lower, StateT.run, state_bind_apply, state_lift_apply, state_map_apply,
      state_modify_apply, simulateQ_map, simulateQ_spec_query,
      bind_pure_comp, RegistrationNativeExperiment.trusted, RegistrationNativeExperiment.world,
      RegistrationNativeExperiment.server, RegistrationWorldAuthentication.project,
      RegistrationInputs.hashBytes, TranscriptAuthParts.absSlice, Std.Array.to_slice,
      recordProject, project, Functor.map_map, Prod.map, id_eq, map_pure, pure_bind]; rfl
  | rootKdf request =>
    obtain ⟨reply, source⟩ : ∃ reply, ∀ cache : CtxRomAuth.CtxRO.QueryCache,
        (RegistrationRecordPrimitives.implementation (setup sharedTag hmac).source (wire).frameWrite
          (.rootKdf request)).run ((), cache) = pure (reply, ((), cache)) := ⟨_, fun cache => rfl⟩
    change (Prod.map id recordProject <$> (lower (setup sharedTag hmac) checks (representation sharedTag hmac) created
      (do RegistrationNativeBeaconFrontend.updateEnv fun env => {env with recordRequests := env.recordRequests ++
        [RegistrationWorldAgreement.recordCall (.rootKdf request)]}
          RegistrationNativeBeaconFrontend.sample (Prod.fst <$> (RegistrationRecordPrimitives.implementation
            (setup sharedTag hmac).source (wire).frameWrite (.rootKdf request)).run ((), ∅)))).run before) = _
    rw [source ∅, source (recordProject before).2]
    simp only [map_pure, RegistrationNativeBeaconFrontend.sample, simulateQ_pure, lower,
      RegistrationNativeBeaconFrontend.updateEnv, StateT.run, state_bind_apply, state_lift_apply,
      state_modify_apply, state_pure_apply, state_map_apply, simulateQ_pure,
      Prod.map, id_eq, map_pure, pure_bind, recordProject, project]

  | initialKdf request =>
    obtain ⟨reply, source⟩ : ∃ reply, ∀ cache : CtxRomAuth.CtxRO.QueryCache,
        (RegistrationRecordPrimitives.implementation (setup sharedTag hmac).source (wire).frameWrite
          (.initialKdf request)).run ((), cache) = pure (reply, ((), cache)) := ⟨_, fun cache => rfl⟩
    change (Prod.map id recordProject <$> (lower (setup sharedTag hmac) checks (representation sharedTag hmac) created
      (do RegistrationNativeBeaconFrontend.updateEnv fun env => {env with recordRequests := env.recordRequests ++
        [RegistrationWorldAgreement.recordCall (.initialKdf request)]}
          RegistrationNativeBeaconFrontend.sample (Prod.fst <$> (RegistrationRecordPrimitives.implementation
            (setup sharedTag hmac).source (wire).frameWrite (.initialKdf request)).run ((), ∅)))).run before) = _
    rw [source ∅, source (recordProject before).2]
    simp only [map_pure, RegistrationNativeBeaconFrontend.sample, simulateQ_pure, lower,
      RegistrationNativeBeaconFrontend.updateEnv, StateT.run, state_bind_apply, state_lift_apply,
      state_modify_apply, state_pure_apply, state_map_apply, simulateQ_pure,
      Prod.map, id_eq, map_pure, pure_bind, recordProject, project]

  | ratchetKdf request =>
    obtain ⟨reply, source⟩ : ∃ reply, ∀ cache : CtxRomAuth.CtxRO.QueryCache,
        (RegistrationRecordPrimitives.implementation (setup sharedTag hmac).source (wire).frameWrite
          (.ratchetKdf request)).run ((), cache) = pure (reply, ((), cache)) := ⟨_, fun cache => rfl⟩
    change (Prod.map id recordProject <$> (lower (setup sharedTag hmac) checks (representation sharedTag hmac) created
      (do RegistrationNativeBeaconFrontend.updateEnv fun env => {env with recordRequests := env.recordRequests ++
        [RegistrationWorldAgreement.recordCall (.ratchetKdf request)]}
          RegistrationNativeBeaconFrontend.sample (Prod.fst <$> (RegistrationRecordPrimitives.implementation
            (setup sharedTag hmac).source (wire).frameWrite (.ratchetKdf request)).run ((), ∅)))).run before) = _
    rw [source ∅, source (recordProject before).2]
    simp only [map_pure, RegistrationNativeBeaconFrontend.sample, simulateQ_pure, lower,
      RegistrationNativeBeaconFrontend.updateEnv, StateT.run, state_bind_apply, state_lift_apply,
      state_modify_apply, state_pure_apply, state_map_apply, simulateQ_pure,
      Prod.map, id_eq, map_pure, pure_bind, recordProject, project]

  | «seal» request =>
    obtain ⟨reply, source⟩ : ∃ reply, ∀ cache : CtxRomAuth.CtxRO.QueryCache,
        (RegistrationRecordPrimitives.implementation (setup sharedTag hmac).source (wire).frameWrite
          (.«seal» request)).run ((), cache) = pure (reply, ((), cache)) := ⟨_, fun cache => rfl⟩
    change (Prod.map id recordProject <$> (lower (setup sharedTag hmac) checks (representation sharedTag hmac) created
      (do RegistrationNativeBeaconFrontend.updateEnv fun env => {env with recordRequests := env.recordRequests ++
        [RegistrationWorldAgreement.recordCall (.«seal» request)]}
          RegistrationNativeBeaconFrontend.sample (Prod.fst <$> (RegistrationRecordPrimitives.implementation
            (setup sharedTag hmac).source (wire).frameWrite (.«seal» request)).run ((), ∅)))).run before) = _
    rw [source ∅, source (recordProject before).2]
    simp only [map_pure, RegistrationNativeBeaconFrontend.sample, simulateQ_pure, lower,
      RegistrationNativeBeaconFrontend.updateEnv, StateT.run, state_bind_apply, state_lift_apply,
      state_modify_apply, state_pure_apply, state_map_apply, simulateQ_pure,
      Prod.map, id_eq, map_pure, pure_bind, recordProject, project]

  | write request =>
    obtain ⟨reply, source⟩ : ∃ reply, ∀ cache : CtxRomAuth.CtxRO.QueryCache,
        (RegistrationRecordPrimitives.implementation (setup sharedTag hmac).source (wire).frameWrite
          (.write request)).run ((), cache) = pure (reply, ((), cache)) := by cases request <;> exact ⟨_, fun cache => rfl⟩
    change (Prod.map id recordProject <$> (lower (setup sharedTag hmac) checks (representation sharedTag hmac) created
      (do RegistrationNativeBeaconFrontend.updateEnv fun env => {env with recordRequests := env.recordRequests ++
        [RegistrationWorldAgreement.recordCall (.write request)]}
          RegistrationNativeBeaconFrontend.sample (Prod.fst <$> (RegistrationRecordPrimitives.implementation
            (setup sharedTag hmac).source (wire).frameWrite (.write request)).run ((), ∅)))).run before) = _
    rw [source ∅, source (recordProject before).2]
    simp only [map_pure, RegistrationNativeBeaconFrontend.sample, simulateQ_pure, lower,
      RegistrationNativeBeaconFrontend.updateEnv, StateT.run, state_bind_apply, state_lift_apply,
      state_modify_apply, state_pure_apply, state_map_apply, simulateQ_pure,
      Prod.map, id_eq, map_pure, pure_bind, recordProject, project]

  | openAead request =>
    obtain ⟨reply, source⟩ : ∃ reply, ∀ cache : CtxRomAuth.CtxRO.QueryCache,
        (RegistrationRecordPrimitives.implementation (setup sharedTag hmac).source (wire).frameWrite
          (.openAead request)).run ((), cache) = pure (reply, ((), cache)) := ⟨_, fun cache => rfl⟩
    change (Prod.map id recordProject <$> (lower (setup sharedTag hmac) checks (representation sharedTag hmac) created
      (do RegistrationNativeBeaconFrontend.updateEnv fun env => {env with recordRequests := env.recordRequests ++
        [RegistrationWorldAgreement.recordCall (.openAead request)]}
          RegistrationNativeBeaconFrontend.sample (Prod.fst <$> (RegistrationRecordPrimitives.implementation
            (setup sharedTag hmac).source (wire).frameWrite (.openAead request)).run ((), ∅)))).run before) = _
    rw [source ∅, source (recordProject before).2]
    simp only [map_pure, RegistrationNativeBeaconFrontend.sample, simulateQ_pure, lower,
      RegistrationNativeBeaconFrontend.updateEnv, StateT.run, state_bind_apply, state_lift_apply,
      state_modify_apply, state_pure_apply, state_map_apply, simulateQ_pure,
      Prod.map, id_eq, map_pure, pure_bind, recordProject, project]

private theorem honest_open (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (input : RawCtxWholeOwner.OpenInput)
    (body tag : Pqxdh.Bytes) (plaintext : Slice U8) (digest : CtxRomAuth.CtxDigest)
    (cache : CtxRomAuth.CtxRO.QueryCache)
    (payload : input.context.frame.payload = body ++ tag ++ digest.toList) (nonempty : body ≠ [])
    (width : input.context.associatedData.length = 151)
    (sealed : source.crypto.aeadSeal (RepresentationBridge.absMaterial input.material).1
      (RepresentationBridge.absMaterial input.material).2 input.context.associatedData
      (TranscriptAuthParts.absSlice plaintext) = (body, tag))
    (cached : cache ((), Pqxdh.ctxPreimage (RepresentationBridge.absMaterial input.material)
      ⟨input.context.associatedData, input.sequence.val, input.context.frame.sender.val⟩ tag) = some digest) :
    (RegistrationBeaconBoundSource.primitive (Auxiliary := Unit) source writer (.inr input)).run ((), cache) =
      pure (.Some (TranscriptAuthParts.absSlice plaintext), ((), cache)) := by
  have tagLength : tag.length = 16 := by
    have actual := source.crypto.aeadSeal_tag_length (RepresentationBridge.absMaterial input.material).1
      (RepresentationBridge.absMaterial input.material).2 input.context.associatedData (TranscriptAuthParts.absSlice plaintext)
    rw [sealed] at actual
    exact actual
  have slices := PqxdhServerAuthNegativeControl.fromPayload_honest body tag digest.toList nonempty tagLength (by simp)
  have opened := source.crypto.aead_open_seal (RepresentationBridge.absMaterial input.material).1
    (RepresentationBridge.absMaterial input.material).2 input.context.associatedData (TranscriptAuthParts.absSlice plaintext)
  rw [sealed] at opened
  simp only [RegistrationBeaconBoundSource.primitive, QueryImpl.apply_compose,
    RawCtxSourceOpen.nativeAdapter, RawCtxSourceOpen.openInput, payload, slices, width, ite_true,
    RawCtxSourceOpen.openSlices, simulateQ_bind, simulateQ_spec_query, RawCtxSourceOpen.openLift,
    RegistrationRawReceiveBridge.modelAdapter, RegistrationRawReceiveBridge.implementation,
    RegistrationRawReceiveBridge.primitiveImplementation, StateT.run_bind]
  have hashHit : (simulateQ (MldsaSharedSource.implementation source writer)
      (MldsaSharedNative.authLift ((), RawCtxSourceOpen.hashInput input
        ⟨body ++ tag, tag, digest.toList⟩))).run ((), cache) = pure (digest, ((), cache)) := by
    simp only [MldsaSharedNative.authLift, simulateQ_spec_query]
    change (fun result => (result.1, ((), result.2))) <$>
      (CtxRomAuth.ctxRandomOracle ((), RawCtxSourceOpen.hashInput input
        ⟨body ++ tag, tag, digest.toList⟩)).run cache = _
    rw [show (CtxRomAuth.ctxRandomOracle ((), RawCtxSourceOpen.hashInput input
        ⟨body ++ tag, tag, digest.toList⟩)).run cache = pure (digest, cache) from
      QueryImpl.withCaching_run_some _ cached]
    rfl
  rw [hashHit]
  simp only [simulateQ_pure, StateT.run_pure, StateT.run_bind, pure_bind, RegistrationRawSealBridge.toOption,
    RegistrationAuthenticationShared.digest_array_bytes, Option.map_some, ite_true,
    simulateQ_bind, simulateQ_spec_query, RawCtxSourceOpen.openLift, RegistrationRawReceiveBridge.modelAdapter,
    RegistrationRawReceiveBridge.implementation, RegistrationRawReceiveBridge.primitiveImplementation]
  change (pure ((RegistrationRawSealBridge.toOption (RegistrationAuthenticationShared.openedBytes
      (RawCtxSourceOpen.baseOpen source.crypto (RawCtxSourceOpen.baseInput input
        ⟨body ++ tag, tag, digest.toList⟩)))).map TranscriptAuthParts.absSlice, ((), cache)) : ProbComp _) = _
  simp only [RawCtxSourceOpen.baseInput]
  rw [RawCtxSourceOpen.baseOpen_combined _ _ _ _ _ _ tagLength, opened,
    RegistrationRawSealBridge.opened_roundtrip]
  rfl

private theorem lower_record {A : Type} (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (work : OracleComp RegistrationRecordPrimitives.Spec A) :
    lower (n := n) (source := control) (setup sharedTag hmac) checks (representation sharedTag hmac) created
      (simulateQ (RegistrationNativeBeaconFrontend.record (setup sharedTag hmac) wire) work) =
      simulateQ (fun query => lower (setup sharedTag hmac) checks (representation sharedTag hmac) created
        (RegistrationNativeBeaconFrontend.record (setup sharedTag hmac) wire query)) work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, RegistrationNativeResponseAuthentication.lower_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativeResponseAuthentication.lower_bind, ih]

/-- Every actual lowered record execution projects to the same source controller and its reached shared cache. -/
theorem native_record (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (capability : agreement.BeaconAgreement) (before after : Local n Unit control)
    (reply : RustM RegistrationBeaconRecordExecutor.Result)
    (supported : (reply, after) ∈ support ((lower (setup sharedTag hmac) checks (representation sharedTag hmac) created
      (simulateQ (RegistrationNativeBeaconFrontend.record (setup sharedTag hmac) wire)
        (RegistrationBeaconRecordExecutor.begin capability))).run before)) :
    (reply, ((), (project after).2)) ∈ support
      ((RegistrationBeaconRecordExecutor.execute (setup sharedTag hmac).source (wire).frameWrite capability).run
        ((), (project before).2)) := by
  have same : Prod.map id recordProject <$>
      (lower (setup sharedTag hmac) checks (representation sharedTag hmac) created
        (simulateQ (RegistrationNativeBeaconFrontend.record (setup sharedTag hmac) wire)
          (RegistrationBeaconRecordExecutor.begin capability))).run before =
      (RegistrationBeaconRecordExecutor.execute (setup sharedTag hmac).source (wire).frameWrite capability).run
        (recordProject before) := by
    rw [lower_record]
    exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ recordProject
      (record_query sharedTag hmac created) _ before
  change (reply, recordProject after) ∈ support
    ((RegistrationBeaconRecordExecutor.execute (setup sharedTag hmac).source (wire).frameWrite capability).run (recordProject before))
  rw [← same, support_map]
  exact Set.mem_image_of_mem (Prod.map id recordProject) supported

/-- The actual Beacon controller opens the recorded first source ciphertext and retains its complete consumed kernel. -/
theorem record_opens (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option Response × Ledger) × Native) × Unit)
    (receipt : BuildReceipt sharedTag hmac created reached) (capability : agreement.BeaconAgreement)
    (root : capability.root.bytes = receipt.token.agreement.root.bytes)
    (associated : capability.binding.associated_data = receipt.initial.binding.associated_data)
    (ciphertext : capability.application_ciphertext = receipt.hashed.ciphertext)
    (sender : capability.candidate.server_binding.identity_key_id = receipt.initial.candidate.server_identity_key_id)
    (assigned : capability.candidate.assigned_key_id = receipt.initial.candidate.key_id)
    (before after : Local n Unit control) (reply : RustM RegistrationBeaconRecordExecutor.Result)
    (extension : RegistrationNativeWorldCache.cache reached.1.2 ≤ (project before).2)
    (supported : (reply, after) ∈ support ((lower (setup sharedTag hmac) checks (representation sharedTag hmac) created
      (simulateQ (RegistrationNativeBeaconFrontend.record (setup sharedTag hmac) wire)
        (RegistrationBeaconRecordExecutor.begin capability))).run before)) :
    ∃ completed, reply = .ok (.Ok completed) ∧
      completed.kernel = PqxdhRecordLiftWorld.kernel .beacon
        (PqxdhOrderedChainHybrids.nextChain (PqxdhServerAuthKeySchedule.fromRoot (setup sharedTag hmac).source
          (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)).1,
          (PqxdhServerAuthKeySchedule.fromRoot (setup sharedTag hmac).source
            (RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes)).2) ∧
      completed.binding.assigned_key_id = capability.candidate.assigned_key_id := by
  let source := (setup sharedTag hmac).source
  let rootValue := RegistrationBoundSource.rootValue receipt.token.agreement.root.bytes
  let output := PqxdhServerAuthKeySchedule.fromRoot source rootValue
  let descriptor : RegistrationBeaconBoundSource.PublicAgreement :=
    ⟨capability.candidate, capability.binding, capability.application_ciphertext⟩
  let kernel := PqxdhRecordLiftWorld.kernel .beacon (PqxdhOrderedChainHybrids.nextChain output.1, output.2)
  have actualCapability : capability = RegistrationBeaconBoundSource.atRoot descriptor rootValue := by
    cases capability
    simp only [RegistrationBeaconBoundSource.atRoot, descriptor, RegistrationBoundSource.root_value_array, rootValue]
    congr 2
    exact congrArg ratchet.RatchetChain.mk root
  obtain ⟨header, plaintext, digest, headerBytes, plaintextBytes, nine, raw, cached⟩ :=
    record_bytes sharedTag hmac created reached receipt
  let input := RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOneOpen.opened descriptor output
  have payload : input.context.frame.payload = TranscriptAuthParts.absSlice plaintext ++
      PqxdhRefinement.absBytes (Std.Array.repeat 16#usize 0#u8) ++ digest.toList := by
    change TranscriptAuthParts.absSlice capability.application_ciphertext = _
    rw [ciphertext]
    simp only [TranscriptAuthParts.absSlice, raw, List.map_append]
    rw [← RegistrationAuthenticationShared.digest_array_bytes digest]
    rfl
  have nonempty : TranscriptAuthParts.absSlice plaintext ≠ [] := by
    have length : (TranscriptAuthParts.absSlice plaintext).length = 9 := by simp only [TranscriptAuthParts.absSlice, List.length_map, nine]
    intro empty
    simp only [empty, List.length_nil] at length
    omega
  have width : input.context.associatedData.length = 151 := by simp [input, RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOneOpen.opened,
    RegistrationBeaconBoundSource.context, descriptor, PqxdhRefinement.absBytes]
  have valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor) := by
    refine ⟨rfl, ?_, width⟩
    change 80 < input.context.frame.payload.length
    rw [payload]
    simp [TranscriptAuthParts.absSlice, PqxdhRefinement.absBytes, nine]
  have material : input.material = receipt.trace.aead.pending.seal.material := (aead_material sharedTag hmac created reached receipt).symm
  have sealed : source.crypto.aeadSeal (RepresentationBridge.absMaterial input.material).1
      (RepresentationBridge.absMaterial input.material).2 input.context.associatedData
      (TranscriptAuthParts.absSlice plaintext) = (TranscriptAuthParts.absSlice plaintext,
        PqxdhRefinement.absBytes (Std.Array.repeat 16#usize 0#u8)) := by rfl
  have hashHit : (project before).2 ((), Pqxdh.ctxPreimage (RepresentationBridge.absMaterial input.material)
      ⟨input.context.associatedData, input.sequence.val, input.context.frame.sender.val⟩
      (PqxdhRefinement.absBytes (Std.Array.repeat 16#usize 0#u8))) = some digest := by
    change (project before).2 ((), Pqxdh.ctxPreimage (RepresentationBridge.absMaterial input.material)
      ⟨PqxdhRefinement.absBytes capability.binding.associated_data, 1,
        capability.candidate.server_binding.identity_key_id.val⟩ _) = _
    rw [material, associated, sender]
    exact extension cached
  have opened := honest_open source (wire).frameWrite input (TranscriptAuthParts.absSlice plaintext)
    (PqxdhRefinement.absBytes (Std.Array.repeat 16#usize 0#u8)) plaintext digest (project before).2
    payload nonempty width sealed hashHit
  have headerPrefix : (plaintext.val.take 8).map PqxdhRefinement.absByte = Pqxdh.LE64 capability.candidate.assigned_key_id.val := by
    have head : plaintext.val.take 8 = header.val := by
      simpa only [plaintextBytes, header.property, UScalar.ofNatCore_val_eq] using (List.take_left : (header.val ++ receipt.initial.application.val).take header.val.length = header.val)
    rw [head]
    exact headerBytes.trans (congrArg Pqxdh.LE64 (congrArg (fun value : U64 => value.val) assigned).symm)
  let completed := RegistrationRawReceiveBridge.completed
    (RegistrationBeaconBoundSource.atRoot descriptor RegistrationBoundKeySchedule.zero) kernel plaintext
  have admitted : RegistrationBeaconBoundSource.observe descriptor kernel
      (RawCtxOwnerResult.mapReply (RawCtxWholeOwner.decrypted input) (.Some (TranscriptAuthParts.absSlice plaintext))) =
      .ok (.Ok completed) := by
    simp only [RegistrationBeaconBoundSource.observe, RegistrationRawReceiveBridge.finishAdmission,
      RawCtxOwnerResult.mapReply, RawCtxWholeOwner.decrypted, RegistrationRawSealBridge.opened_roundtrip]
    simp only [input, RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOneOpen.opened,
      RegistrationBeaconBoundSource.context, RegistrationBeaconBoundSource.frame, descriptor,
      RegistrationBeaconBoundSource.atRoot, true_and, nine, headerPrefix]
    rfl
  have run : (RegistrationBeaconRecordExecutor.execute source (wire).frameWrite capability).run ((), (project before).2) =
      pure (.ok (.Ok completed), ((), (project before).2)) := by
    rw [actualCapability, RegistrationBeaconBoundSource.source_factor source (wire).frameWrite
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.erased.bytes, RegistrationBeaconSeed.program_source,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOneOpen.program_one, ite_eq_left valid,
      simulateQ_map, simulateQ_spec_query, StateT.run_map, opened, map_pure]
    exact congrArg (fun value => pure (value, ((), (project before).2))) admitted
  have projected := native_record sharedTag hmac created capability before after reply supported
  rw [run, mem_support_pure_iff, Prod.mk.injEq] at projected
  exact ⟨completed, projected.1, rfl, rfl⟩

#guard_full_output_values record_opens includes [record_bytes, aead_material, honest_open, native_record,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOneOpen.program_one]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.ad_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.ad_agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.initial_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.initial_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.ratchet_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.ratchet_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.commitment_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.commitment_cached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.source_ratchet_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.source_ratchet_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.server_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.server_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.record_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.record_bytes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.native_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.native_record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.record_opens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.record_opens
