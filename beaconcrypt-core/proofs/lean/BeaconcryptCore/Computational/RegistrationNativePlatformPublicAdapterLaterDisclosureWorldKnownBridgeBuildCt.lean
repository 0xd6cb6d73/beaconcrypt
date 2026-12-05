-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeLink
import BeaconcryptCore.Computational.RegistrationNativePlatformResponseBranchFields
import BeaconcryptCore.Computational.RegistrationNativeServerPublicContents
/-! The Build response carries the taken token's KEM ciphertext (A-FA-17 step V3, R6 owner half, C2b.4 step 3).

* Completion stage (`stage_finish`): a completion that publishes reaches its completion service with a public initializer whose candidate ciphertext is the ciphertext of the moved token (lookup, occupancy admission and AD hash keep the candidate; `RegistrationNativeServerPublicContents.initial` under private root restoration at the zero roots).
* Root-reference frontend (`frontend_service`): a publishing Build moved a live token and reached the completion service with that initializer, and the published bytes are the service's.
* World Build with the concrete source writer (`world_build_ciphertext`) and the native Build query (`native_build_ciphertext`): a published response reads on the concrete wire to a packet whose KEM ciphertext is the moved token's `agreement.pending.kem_ciphertext` (`RegistrationNativePlatformResponseBranchFields.branch`, `RegistrationNativeConcreteCodec.response_readback`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Server)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup (Lookup)

/-! ## Completion stage -/

private theorem begin_ready (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin) (ready : Server)
    (application : Slice U8) (lookup : Lookup)
    (begun : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application =
      .ok (.Ok lookup)) :
    lookup.ready = ready := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin at begun
  cases next : pqxdh.server_next_key_id control with
  | fail error => simp [next] at begun
  | div => simp [next] at begun
  | ok result =>
    cases result with
    | Err previous =>
      simp only [next, bind_tc_ok] at begun
      cases begun
    | Ok keyId =>
      simp only [next, bind_tc_ok] at begun
      cases begun
      rfl

/-- Occupancy admission followed by a successful AD continuation keeps the moved token's KEM ciphertext in the public initializer. -/
private theorem initial_ciphertext (lookup : Lookup) (occupied : Bool) (pending : RegistrationBoundKeySchedule.PublicAd)
    (resumed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied = .ok (.Ok pending))
    (reply : RegistrationServerAdHash.DigestReply) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (derived : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume pending reply = .ok (.Ok initial)) :
    initial.candidate.kem_ciphertext = lookup.ready.agreement.pending.kem_ciphertext := by
  let roots := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots
  have admission := RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume_source roots lookup occupied
  rw [resumed] at admission
  have hashed := RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.ad_resume_source roots
    lookup.ready.reference pending reply
  rw [derived] at hashed
  cases reply with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.nativeAd,
      RegistrationBoundKeySchedule.restoreAd, registration.ServerAdHash.resume] at hashed
    cases abort : pqxdh.server_abort_candidate pending.candidate <;>
      simp [abort, RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
        RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful] at hashed
  | some digest =>
    cases occupied with
    | false =>
      have admitted : RegistrationAd.ServerAdmission lookup.control lookup.pin .Available
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native roots lookup.ready) lookup.application
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots lookup.ready.reference initial) :=
        ⟨_, digest, by simpa [peer.CompletionLookup.resume,
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.native,
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token,
            RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
            RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful] using admission,
          by simpa [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
            RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful] using hashed⟩
      exact (RegistrationNativeServerPublicContents.initial _ _ _ _ _ _ admitted).2.2.2
    | true =>
      have admitted : RegistrationAd.ServerAdmission lookup.control lookup.pin .Occupied
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native roots lookup.ready) lookup.application
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots lookup.ready.reference initial) :=
        ⟨_, digest, by simpa [peer.CompletionLookup.resume,
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.native,
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token,
            RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
            RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful] using admission,
          by simpa [RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
            RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful] using hashed⟩
      exact (RegistrationNativeServerPublicContents.initial _ _ _ _ _ _ admitted).2.2.2

section Stage
variable {ι A B Encoded : Type} {spec : OracleSpec ι}

/-- A publishing completion stage reaches its completion service at the moved reference with an initializer carrying the moved token's KEM ciphertext. -/
theorem stage_finish
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT A (StateT B (OracleComp spec))))
    (pin : StateT A (StateT B (OracleComp spec)) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT A (StateT B (OracleComp spec)) Bool) (present : U64 → StateT A (StateT B (OracleComp spec)) Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish (StateT A (StateT B (OracleComp spec)))
      Encoded)
    (control : pqxdh.ServerState) (ready : Server) (application : Slice U8) (a : A) (b : B) (f)
    (hf : f ∈ support (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete hash pin reserve present
      finish control ready application).run a).run b))
    (value : U64 × Encoded) (published : f.1.1 = .ok (some value)) :
    ∃ control' initial a' b', f ∈ support (((finish control' ready.reference initial).run a').run b') ∧
      initial.candidate.kem_ciphertext = ready.agreement.pending.kem_ciphertext := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete, StateT.run_bind,
    mem_support_bind_iff] at hf
  obtain ⟨⟨⟨current, a₁⟩, b₁⟩, -, hf⟩ := hf
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin] at hf
  split at hf
  any_goals (simp only [StateT.run_pure, mem_support_pure_iff] at hf; subst hf; cases published)
  rename_i chosen
  split at hf
  any_goals (simp only [StateT.run_pure, mem_support_pure_iff] at hf; subst hf; cases published)
  rename_i lookup begun
  have sameReady := begin_ready control chosen ready application lookup begun
  split at hf
  swap
  · simp only [StateT.run_pure, mem_support_pure_iff] at hf
    subst hf
    cases published
  simp only [StateT.run_bind, mem_support_bind_iff] at hf
  obtain ⟨⟨⟨occupied, a₂⟩, b₂⟩, -, hf⟩ := hf
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy] at hf
  split at hf
  any_goals (simp only [StateT.run_pure, mem_support_pure_iff] at hf; subst hf; cases published)
  rename_i pending resumed
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive, StateT.run_bind,
    mem_support_bind_iff] at hf
  obtain ⟨⟨⟨hashed, a₃⟩, b₃⟩, called, hf⟩ := hf
  simp only at hf
  split at hf
  any_goals (simp only [StateT.run_pure, mem_support_pure_iff] at hf; subst hf; cases published)
  rename_i initial
  have origin : ∃ reply, RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume pending reply =
      .ok (.Ok initial) := by
    split at called
    · simp only [StateT.run_pure, mem_support_pure_iff] at called
      cases called
    · simp only [StateT.run_pure, mem_support_pure_iff] at called
      cases called
    · simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, mem_support_pure_iff] at called
      obtain ⟨x, -, same⟩ := called
      exact ⟨x.1.1, (congrArg (fun p => p.1.1) same).symm⟩
  simp only [StateT.run_bind, mem_support_bind_iff] at hf
  obtain ⟨⟨⟨admitted, a₄⟩, b₄⟩, -, hf⟩ := hf
  split at hf
  · refine ⟨control, initial, a₄, b₄, ?_, ?_⟩
    · rw [sameReady] at hf
      exact hf
    · obtain ⟨reply, same⟩ := origin
      rw [← sameReady]
      exact initial_ciphertext lookup occupied pending resumed reply initial same
  · simp only [StateT.run_pure, mem_support_pure_iff] at hf
    subst hf
    cases published

/-- A publishing root-reference Build moved a live token and reached the completion service at its reference, with an initializer carrying the moved token's KEM ciphertext, and the service returned the published bytes. -/
theorem frontend_service {S : Type}
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT S (OracleComp spec)))
    (pin : session.ServerAuthenticationPin →
      StateT S (OracleComp spec) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT S (OracleComp spec) Bool) (present : U64 → StateT S (OracleComp spec) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service (StateT S (OracleComp spec)) Encoded)
    (handle : Nat) (application : Option (Slice U8))
    (fs : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (ps : S) (f)
    (hf : f ∈ support (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash pin reserve present
      service handle application).run fs).run ps))
    (keyId : U64) (encoded : Encoded) (published : f.1.1 = .ok (some (keyId, encoded))) :
    ∃ ready, (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle fs).1 = some ready ∧
      ∃ control initial s, ∃ result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) × S,
        result ∈ support ((service control ready.reference initial).run s) ∧
        (∃ peer : peer.PublishedPeer Encoded, result.1 = .ok (.Ok peer) ∧ peer.encoded = encoded) ∧
        initial.candidate.kem_ciphertext = ready.agreement.pending.kem_ciphertext := by
  change f ∈ support (((match RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle fs with
    | (none, current) => pure (.ok none, current)
    | (some ready, current) => match application with
      | none => pure (.ok none, current)
      | some application => (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash pin reserve present
          service ready application).run current : StateT S (OracleComp spec) _)).run ps) at hf
  rcases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle fs with ⟨moved, current⟩
  rw [taken] at hf
  cases moved with
  | none =>
    simp only [StateT.run_pure, mem_support_pure_iff] at hf
    subst hf
    cases published
  | some ready =>
    refine ⟨ready, rfl, ?_⟩
    cases application with
    | none =>
      simp only [StateT.run_pure, mem_support_pure_iff] at hf
      subst hf
      cases published
    | some application =>
      obtain ⟨control', initial, a', b', reached, ciphertext⟩ := stage_finish _ _ _ _ _ _ ready application current ps f hf
        (keyId, encoded) published
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished, StateT.run_bind,
        StateT.run_lift, mem_support_bind_iff, bind_assoc, pure_bind] at reached
      obtain ⟨result, called, reached⟩ := reached
      refine ⟨control', initial, b', result, called, ?_, ciphertext⟩
      simp only [StateT.run] at reached
      subst reached
      revert published
      rcases result with ⟨(_ | ⟨control'', keyId', encoded'⟩) | error | _, after⟩
      all_goals simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit]

end Stage

/-! ## World Build, environment step and native query -/

section Build
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
variable {n : Nat} {E ι P KemSK : Type} {mlSource : RegistrationNativeMldsa.Source} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- The ledger-codec ciphertext of a published response serialization. -/
def ResponseCt (serialized : Pqxdh.Bytes) (ciphertext : Array U8 1088#usize) : Prop :=
  ((RegistrationNativeWire.ledgerCodec canonWire).read2 serialized).bind (RegistrationNativeWire.ledgerCodec canonWire).ciphertext =
    some ciphertext

/-- The World Build with the concrete source writer: a published response serialization reads on the canonical concrete wire to the KEM ciphertext of the moved token. -/
theorem world_build_ciphertext (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8)) (before : State n mlSource KemSK P) (q)
    (hq : q ∈ support ((build hide setup credential view failure allocation erased reservePeer helper
      (RegistrationNativePlatformConcreteSource.writer reservePackets) hmac handle application).run before))
    (keyId : U64) (encoded : alloc.vec.Vec U8) (published : q.1 = .ok (some (keyId, encoded))) :
    ∃ ready, (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).1 = some ready ∧
      ResponseCt (TranscriptAuthParts.absSlice encoded) ready.agreement.pending.kem_ciphertext := by
  simp only [build, StateT.run, support_map] at hq
  obtain ⟨f, hf, rfl⟩ := hq
  obtain ⟨ready, taken, control, initial, s, result, called, ⟨peer, returned, peerEncoded⟩, ciphertext⟩ :=
    frontend_service _ _ _ _ _ handle application _ _ f hf keyId encoded published
  refine ⟨ready, taken, ?_⟩
  simp only [service] at called
  split at called
  · simp only [collapse, StateT.run] at called
    have bare := support_simulate_subset _ _ called
    rcases result with ⟨reply, after⟩
    simp only at returned
    subst returned
    obtain ⟨⟨view', encodedView, viewCt⟩, -⟩ := RegistrationNativePlatformResponseBranchFields.branch setup.source view failure
      allocation erased helper (RegistrationNativeMldsa.owned mlSource credential) reservePackets control initial _ peer s after bare
    have readback := RegistrationNativePlatformConcreteSource.response_readback view' _ encodedView
    rw [peerEncoded] at readback
    unfold ResponseCt
    change (RegistrationNativeWire.readResponse RegistrationNativePlatformConcreteSource.wire (TranscriptAuthParts.absSlice encoded)).bind
      (fun packet => some packet.public.kem_cipher_text) = _
    rw [readback]
    exact congrArg some (viewCt.trans ciphertext)
  · simp only [StateT.run_pure, mem_support_pure_iff] at called
    subst called
    cases returned

local notation "concreteWriter" => RegistrationNativePlatformConcreteSource.writer reservePackets

/-- A decorated environment Build step with the concrete source writer: a published response carries the KEM ciphertext of the token it moved out of the entry state's store. -/
theorem step_build_ciphertext (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (session : Nat) (payload : Option Pqxdh.Bytes) (s : EA n mlSource KemSK P × Log n) (y)
    (hy : y ∈ support ((ghostStep setup checks representation concreteWriter credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared ⟨.build session payload, trivial⟩).run s))
    (response : PqxdhServerRegistrationPublication.Response) (published : y.1 = some response) :
    ∃ ready, (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session s.1.entry).1 = some ready ∧
      ResponseCt response.serialized ready.agreement.pending.kem_ciphertext := by
  have annotated : ∀ (payload : Option (Slice U8)) y, y ∈ support ((ghostAnnotated setup checks representation concreteWriter
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared
      (.inl (.inr (.build session payload)))).run s) → y.1 = some response →
      ∃ ready, (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session s.1.entry).1 =
        some ready ∧ ResponseCt response.serialized ready.agreement.pending.kem_ciphertext := by
    intro payload y hy published
    obtain ⟨r, hr, reply, -, -, -, -⟩ := annotated_support setup checks representation concreteWriter credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared _ s y hy
    obtain ⟨t, ht, rfl⟩ := tap_support _ _ _ r hr
    change t ∈ support (((fun result => RegistrationNativeRawAdapter.responseOption
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result)) <$>
      build (slotOf false) setup credential view failure allocation erased reservePeer helper concreteWriter setup.hmac session
        (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))).run s.1.entry) at ht
    rw [StateT.run_map, support_map] at ht
    obtain ⟨q, hq, rfl⟩ := ht
    rw [reply] at published
    rcases result : q.1 with (_ | ⟨kid, bytes⟩) | error | _
    all_goals simp only [result, RegistrationNativeRawAdapter.responseOption, RegistrationNativeRawAdapter.resultOption,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply] at published
    all_goals try cases published
    · exact world_build_ciphertext setup reservePackets credential view failure allocation reservePeer erased helper _ _ _ _ _ q hq
        kid bytes result
  change y ∈ support ((simulateQ (ghostAnnotated setup checks representation concreteWriter credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.build session payload)))).run s) at hy
  cases payload with
  | none =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at hy
      exact annotated none y hy published
  | some bytes =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at hy
      split at hy
      · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at hy
        exact annotated _ y hy published
      · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
        subst hy
        cases published

/-- Native-level decorated Build query with the concrete source writer (any World, any reserve): a published response carries, on the canonical concrete wire, the KEM ciphertext of the token moved out of the store of the entry state before the query. -/
theorem native_build_ciphertext {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserve : Nat → StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp)) (session : Nat) (payload : Option Pqxdh.Bytes)
    (x : (EA n mlSource KemSK P × Log n) × W) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation concreteWriter credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) reserve world
      (.inr (.build session payload))).run x))
    (response : PqxdhServerRegistrationPublication.Response) (published : y.1 = some response) :
    ∃ ready, (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take session x.1.1.entry).1 = some ready ∧
      ResponseCt response.serialized ready.agreement.pending.kem_ciphertext := by
  have bare := native_bare _ _ world _ x y hy
  simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
    RegistrationNativePlatformGatedNativeEntropy.post, bind_pure, RegistrationNativeEntropyWorld.environmentStep,
    StateT.run] at bare
  exact step_build_ciphertext setup checks representation reservePackets credential view failure allocation reserveRegistration
    reservePeer erased helper selectedAccept selected prepared session payload x.1 _ (support_simulate_subset _ _ bare) response
    published

end Build

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.stage_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.stage_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontend_service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontend_service

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ResponseCt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ResponseCt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_ciphertext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_build_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_build_ciphertext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_build_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_build_ciphertext
