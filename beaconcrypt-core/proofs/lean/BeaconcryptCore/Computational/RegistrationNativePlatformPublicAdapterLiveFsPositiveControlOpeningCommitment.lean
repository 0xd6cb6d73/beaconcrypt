-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPhysicalReadyPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRecordHash
/-! The literal original commitment query and configured first opening succeed at their same cached transcript and admitted plaintext. These local cache/parser/header facts remain for internal propagation from the actual source publication, and every reached state and original marker is retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P Send Receive : Type}

/-- The exact typed digest supplied by the same cached transcript passes the original byte comparison. -/
theorem commitment_digest_matches (digest : CtxRomAuth.CtxDigest) :
    RegistrationBeaconRecordExecutor.commitmentMatches (.Some (RegistrationAuthenticationShared.digestArray digest))
      (RegistrationAuthenticationShared.digestArray digest) = true := by
  simp only [RegistrationBeaconRecordExecutor.commitmentMatches, decide_true]

/-- Every actual supported commitment/first-open continuation retains its real hash poststate and opens the same admitted body; the local cached digest, combined frame and full header are actual source-prefix obligations. -/
theorem control_first_commitment_open_success
    (hmac : PqxdhSecretInputKdf.HmacSha512) (sharedTag root : PqxdhSecretInputKdf.RootOutput)
    (wire : RegistrationNativeWire.Wire) (world : CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (send : Send) (receive next : Receive) (material : ratchet.RatchetMaterial)
    (context : record.OpenFrameContext) (agreement : agreement.BeaconAgreement) (plaintext : Slice U8)
    (transcript : commitment.CommitmentTranscript) (digest : CtxRomAuth.CtxDigest)
    (nonempty : 8 < plaintext.val.length)
    (sender : context.sender_kid = agreement.candidate.server_binding.identity_key_id)
    (bytes : (plaintext.val.take 8).map PqxdhRefinement.absByte =
      Pqxdh.LE64 agreement.candidate.assigned_key_id.val)
    (combined : context.base_ciphertext.val = plaintext.val ++ context.tag.val)
    (commitment : context.commitment = RegistrationAuthenticationShared.digestArray digest)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P Unit)
    (cached : sharedCacheH before.2 ((), PqxdhRefinement.absBytes transcript.bytes) = some digest)
    (result : ((RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed
        (RefinedRatchet Send Receive RatchetMaterial)) pqxdh.BeaconAborted) ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P Unit))
    (supported : result ∈ support (simulateQ
      (CellService.impl (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac).source
        world stop + CellService.coins)
      ((((simulateQ (beaconRecordsH
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) wire)
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.program agreement
          (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) transcript)).run owners).run
            environment).run before))) :
    result.1.1.1 = .ok (.Ok ⟨⟨agreement.candidate.server_binding, agreement.candidate.assigned_key_id⟩,
      RegistrationPublication.completedBinding agreement.binding agreement.candidate.assigned_key_id,
      PqxdhServerAuthBeaconFirstOpening.published send next, plaintext.drop 8#usize⟩) ∧
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.program,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at supported
  obtain ⟨hashed, called, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
  have reply := beacon_hash_cached_reply
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) wire root world stop
    transcript owners environment before hashed digest cached called
  have matched : RegistrationBeaconRecordExecutor.commitmentMatches hashed.1.1.1
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context).context.commitment = true := by
    change RegistrationBeaconRecordExecutor.commitmentMatches hashed.1.1.1 context.commitment = true
    rw [reply, commitment]
    exact commitment_digest_matches digest
  simp only [matched, ite_true] at continued
  rw [control_first_aead_program_admitted hmac sharedTag wire send receive next material context agreement plaintext
    nonempty sender bytes combined hashed.1.1.2 hashed.1.2 hashed.2, simulateQ_pure] at continued
  have same := OracleComp.eq_of_mem_support_pure _ continued
  cases same
  exact ⟨rfl, beacon_record_physical_roster _ _ _ (.hash transcript) owners environment before hashed called⟩

attribute [local irreducible] commitment.build_commitment_transcript

/-- The actual sequence-one opening transcript has the exact original CTX bytes for its retained material, associated data, tag and sender. No transcript or hash injectivity is used. -/
theorem first_opening_transcript_ctx (send receive next : ChainH)
    (material : ratchet.RatchetMaterial) (context : record.OpenFrameContext)
    (transcript : commitment.CommitmentTranscript)
    (built : openingTranscriptH (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) material = .ok transcript) :
    PqxdhRefinement.absBytes transcript.bytes = Pqxdh.ctxPreimage
      (PqxdhRefinement.absBytes material.key.bytes, PqxdhRefinement.absBytes material.nonce.bytes)
      ⟨PqxdhRefinement.absBytes context.associated_data, 1, context.sender_kid.val⟩
      (PqxdhRefinement.absBytes context.tag) := by
  obtain ⟨actual, generated, bytes⟩ := PqxdhRefinement.build_commitment_transcript_abs
    material.key.bytes material.nonce.bytes context.associated_data context.tag 1#u64 context.sender_kid
  have sequence : RawCtxInterpretedOpening.sequence
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) = .ok 1#u64 := rfl
  rw [openingTranscriptH, sequence] at built
  have same : actual = transcript := RustM.ok.inj (generated.symm.trans built)
  subst transcript
  exact bytes

attribute [local irreducible] openingInitialH openingTranscriptH beaconRecordsH
  RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment
  RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.program

/-- Literal selected-root initial opening under the same eager control World consumes its genuine first cell and succeeds through the original commitment, AEAD and complete header checks. Parser, cache and plaintext fields are local actual-prefix discharge facts. -/
theorem control_selected_initial_open_success
    (hmac : PqxdhSecretInputKdf.HmacSha512) (sharedTag root : PqxdhSecretInputKdf.RootOutput)
    (wire : RegistrationNativeWire.Wire) (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (context : record.OpenFrameContext) (plaintext : Slice U8) (digest : CtxRomAuth.CtxDigest)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P Unit)
    (rooted : before.2.1.1.roots ready.reference = .root)
    (parsed : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id = .ok (.Some context))
    (nonempty : 8 < plaintext.val.length)
    (sender : context.sender_kid = ready.candidate.server_binding.identity_key_id)
    (bytes : (plaintext.val.take 8).map PqxdhRefinement.absByte = Pqxdh.LE64 ready.candidate.assigned_key_id.val)
    (combined : context.base_ciphertext.val = plaintext.val ++ context.tag.val)
    (commitment : context.commitment = RegistrationAuthenticationShared.digestArray digest)
    (cached : let material := RawCtxFreshChainCut.concreteMaterial (controlWord 1, List.Vector.replicate 12 0)
      sharedCacheH before.2 ((), Pqxdh.ctxPreimage
        (PqxdhRefinement.absBytes material.key.bytes, PqxdhRefinement.absBytes material.nonce.bytes)
        ⟨PqxdhRefinement.absBytes context.associated_data, 1, context.sender_kid.val⟩
        (PqxdhRefinement.absBytes context.tag)) = some digest)
    (result : ((RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH) pqxdh.BeaconAborted) ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P Unit))
    (supported : result ∈ support (simulateQ
      (CellService.impl (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac).source
        (controlWorld direction) stop + CellService.coins)
      ((((openingInitialH (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) wire
        ready).run owners).run environment).run before))) :
    result.1.1.1 = .ok (.Ok ⟨⟨ready.candidate.server_binding, ready.candidate.assigned_key_id⟩,
      RegistrationPublication.completedBinding ready.binding ready.candidate.assigned_key_id,
      PqxdhServerAuthBeaconFirstOpening.published
        (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 1), plaintext.drop 8#usize⟩) ∧
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  let setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac
  let material := RawCtxFreshChainCut.concreteMaterial (controlWord 1, List.Vector.replicate 12 0)
  obtain ⟨receive, transcript, built, run⟩ := control_opening_commitment_run setup wire ready context owners environment before
    direction stop rooted parsed
  rw [run] at supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment] at supported
  have transcriptBytes := first_opening_transcript_ctx
    (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 0) (.serverToBeacon, .lineage 1)
    material context transcript built
  exact control_first_commitment_open_success (Send := ChainH) (Receive := ChainH) hmac sharedTag root wire (controlWorld direction) stop
    (.beaconToServer, .lineage 0) (.serverToBeacon, .lineage 0) (.serverToBeacon, .lineage 1)
    material context (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready) plaintext transcript digest
    nonempty sender bytes combined commitment owners _ before (by rw [transcriptBytes]; exact cached) result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.commitment_digest_matches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.commitment_digest_matches

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_first_commitment_open_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_first_commitment_open_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_opening_transcript_ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_opening_transcript_ctx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_selected_initial_open_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_selected_initial_open_success
