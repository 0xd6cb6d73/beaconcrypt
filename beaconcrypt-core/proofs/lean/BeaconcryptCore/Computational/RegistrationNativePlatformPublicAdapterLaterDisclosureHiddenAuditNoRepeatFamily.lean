-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditNoRepeatQuietScopes

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true

/-! Source quota preservation for the complete actual hidden raw callback family, including concrete Create/Bundle and every refused quiet query. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects Role Slot)
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet (Core entryCore entryPut QuietQuery)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {P E ι KemSK Reader Response : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets

omit primitive in
/-- Actual Create/Bundle and every other quiet callback preserve the owner-index/pool alignment. The concrete writer is the existing configured writer, not a new caller execution certificate. -/
theorem quiet_birth_aligned (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (free : QuietQuery query)
    (before : State n mlSource KemSK P) (result)
    (reached : result ∈ support ((quiet setup checks representation created selected pairs publicKey challenge writer query free).run before))
    (aligned : BirthAligned pairs before.provider.1.keys before.beacons) :
    BirthAligned pairs result.2.provider.1.keys result.2.beacons := by
  rcases query with (coin | command) | refused
  · exact birthKeep_aligned pairs before result.2
      (birth_quiet setup checks representation created selected pairs publicKey challenge writer _ free
        (fun _ _ _ same => by cases same) (fun _ same => by cases same) before result reached) aligned
  · cases command with
    | create edPin mlPin keyId =>
      simp only [quiet, entryZoom_run, support_map] at reached
      obtain ⟨inner, called, rfl⟩ := reached
      exact birth_create_core setup checks representation created selected pairs publicKey challenge writer edPin mlPin keyId
        (entryCore before) inner called aligned
    | bundle index =>
      simp only [quiet, entryZoom_run, support_map] at reached
      obtain ⟨inner, called, rfl⟩ := reached
      have kept := birth_bundle_core setup checks representation created selected pairs publicKey challenge reservePackets index
        (entryCore before) inner called
      exact birth_aligned_same pairs _ _ _ _ aligned (congrArg (fun provider => provider.1.keys) kept.1) kept.2.1
    | accept raw => exact False.elim free
    | build handle application => exact False.elim free
    | finish index raw => exact False.elim free
    | hmac key message | hash bytes | serverSend keyId plaintext | serverRaw raw | beaconSend index plaintext | beaconRaw index raw =>
      exact birthKeep_aligned pairs before result.2
        (birth_quiet setup checks representation created selected pairs publicKey challenge writer _ free
          (fun _ _ _ same => by cases same) (fun _ same => by cases same) before result reached) aligned
  · cases refused <;>
      exact birthKeep_aligned pairs before result.2
        (birth_quiet setup checks representation created selected pairs publicKey challenge writer _ free
          (fun _ _ _ same => by cases same) (fun _ same => by cases same) before result reached) aligned

omit primitive in
private theorem attempt_map_source {A B : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (observe : A → B)
    (work : StateT (State n mlSource KemSK P) (OracleComp (EnvEffects n)) A)
    (before : State n mlSource KemSK P) (book : AttemptState n) :
    (((attemptSource setup codec route (observe <$> work)).run before).run book) =
      (fun result => ((observe result.1.1, result.1.2), result.2)) <$>
        (((attemptSource setup codec route work).run before).run book) := by
  change (simulateQ (attemptEnv setup codec route) ((observe <$> work).run before)).run book = _
  rw [StateT.run_map, simulateQ_map, StateT.run_map]
  rfl

omit primitive in
/-- Every supported actual quiet result preserves both issued-install quotas and the same pool/owner-index alignment. Create, Bundle and failed/refused queries use their original source scopes internally. -/
theorem quiet_monitored_quotas (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (free : QuietQuery query)
    (before : State n mlSource KemSK P) (book : AttemptState n)
    (server : ServerCapacity before (book.counts .server))
    (beacon : BeaconCapacity before.beacons selected (book.counts .beacon))
    (aligned : BirthAligned pairs before.provider.1.keys before.beacons) (result)
    (reached : result ∈ support (((attemptSource setup codec route
      (quiet setup checks representation created selected pairs publicKey challenge writer query free)).run before).run book)) :
    ServerCapacity result.1.2 (result.2.counts .server) ∧
      BeaconCapacity result.1.2.beacons selected (result.2.counts .beacon) ∧
      BirthAligned pairs result.1.2.provider.1.keys result.1.2.beacons := by
  have actual := attempt_source_support setup codec route _ before book result reached
  have counts : ∀ role, result.2.counts role = book.counts role := by
    intro role
    exact attempt_env_count_free setup codec route role _
      (QuietFootprint.quiet_hidden_attempt_free role setup checks representation created selected pairs publicKey challenge writer query free before)
      book result reached
  have frame := world_quiet_step setup checks representation created selected pairs publicKey challenge writer query free before result.1 actual
  have rank := quiet_up setup checks representation created selected pairs publicKey challenge writer query free before result.1 actual
  refine ⟨?_, ?_, quiet_birth_aligned setup checks representation created selected pairs publicKey challenge reservePackets query free before result.1 actual aligned⟩
  · simpa only [counts .server] using server_capacity_frame before result.1.2 (book.counts .server) server
      (congrArg (fun front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State => front.sessions) frame.1) frame.2.2
  · simpa only [counts .beacon] using beacon_capacity_up before.beacons result.1.2.beacons selected (book.counts .beacon) beacon rank

section Family
variable (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

private theorem build_quotas (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (handle : Nat) (application : Option (Slice U8))
    (before : State n mlSource KemSK P) (book : AttemptState n)
    (server : ServerCapacity before (book.counts .server))
    (beacon : BeaconCapacity before.beacons selected (book.counts .beacon))
    (aligned : BirthAligned pairs before.provider.1.keys before.beacons) (result)
    (reached : result ∈ support (((attemptSource setup codec route
      (build (slotOf true) setup credential view failure allocation erased reservePeer helper writer setup.hmac handle application)).run before).run book)) :
    ServerCapacity result.1.2 (result.2.counts .server) ∧
      BeaconCapacity result.1.2.beacons selected (result.2.counts .beacon) ∧
      BirthAligned pairs result.1.2.provider.1.keys result.1.2.beacons := by
  have actual := attempt_source_support setup codec route _ before book result reached
  have frame := build_roster_frame (slotOf true) setup credential view failure allocation erased reservePeer helper writer setup.hmac
    handle application before result.1 actual
  exact ⟨build_monitored_server_capacity setup codec route credential view failure allocation erased reservePeer helper writer setup.hmac
      handle application before book server result reached,
    build_monitored_beacon_capacity setup codec route credential view failure allocation erased reservePeer helper writer setup.hmac
      handle application selected before book beacon result reached,
    by simpa only [frame.1, frame.2] using aligned⟩

section FamilyDispatch
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

/-- Every supported actual raw hidden-family query preserves both role quotas and pool/owner-index alignment. Raw parsing, response maps, application conversion and all refusal paths are the original family dispatch. -/
theorem family_monitored_quotas (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (exposed : Bool)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n mlSource KemSK P) (book : AttemptState n)
    (server : ServerCapacity before (book.counts .server))
    (beacon : BeaconCapacity before.beacons selected (book.counts .beacon))
    (aligned : BirthAligned pairs before.provider.1.keys before.beacons) (result)
    (reached : result ∈ support (((attemptSource setup codec route
      (family setup checks representation created selected pairs publicKey challenge writer credential view failure allocation
        reserveRegistration reservePeer erased helper (slotOf true) exposed query)).run before).run book)) :
    ServerCapacity result.1.2 (result.2.counts .server) ∧
      BeaconCapacity result.1.2.beacons selected (result.2.counts .beacon) ∧
      BirthAligned pairs result.1.2.provider.1.keys result.1.2.beacons := by
  rcases query with (coin | command) | refused
  · exact quiet_monitored_quotas setup checks representation created selected pairs publicKey challenge reservePackets codec route (.inl (.inl coin)) trivial
      before book server beacon aligned result reached
  · cases command with
    | accept raw =>
      change (Option Nat × State n mlSource KemSK P) × AttemptState n at result
      cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
      | none =>
        simp only [family, parsed] at reached
        change result ∈ support (pure ((none, before), book) : ProbComp _) at reached
        rw [mem_support_pure_iff] at reached
        subst result
        exact ⟨server, beacon, aligned⟩
      | some packet =>
        simp only [family, parsed] at reached
        change result ∈ support (((attemptSource setup codec route
          (RegistrationNativeRawAdapter.resultOption <$>
            accept setup.source setup.hmac (agreementServer setup checks representation created.seed selected pairs publicKey challenge exposed)
              setup.source.crypto mlSource.verify reserveRegistration packet)).run before).run book) at reached
        rw [attempt_map_source, support_map] at reached
        obtain ⟨actual, called, rfl⟩ := reached
        exact accept_monitored_quotas setup codec route checks representation created.seed selected pairs publicKey challenge exposed
          setup.source.crypto mlSource.verify reserveRegistration packet before book server beacon aligned actual called
    | build handle payload =>
      change result ∈ support (((attemptSource setup codec route
        ((fun reply => RegistrationNativeRawAdapter.responseOption
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply reply)) <$>
          build (slotOf true) setup credential view failure allocation erased reservePeer helper writer setup.hmac handle
            (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)))).run before).run book) at reached
      rw [attempt_map_source, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact build_quotas setup selected pairs reservePackets credential view failure allocation reservePeer erased helper codec route handle
        (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)) before book server beacon aligned actual called
    | finish index raw =>
      change result ∈ support (((attemptSource setup codec route (RegistrationNativeRawAdapter.resultOption <$>
        finish (slotOf true) setup.hmac (agreementBeacon setup selected pairs publicKey challenge exposed) setup
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index
          (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)))).run before).run book) at reached
      rw [attempt_map_source, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact finish_monitored_quotas setup codec route _ selected pairs publicKey challenge exposed index _ before book server beacon aligned actual called
    | create edPin mlPin keyId | bundle index | hmac key message | hash bytes | serverSend keyId plaintext | serverRaw raw | beaconSend index plaintext | beaconRaw index raw =>
      refine quiet_monitored_quotas setup checks representation created selected pairs publicKey challenge reservePackets codec route _ ?_
        before book server beacon aligned result reached
      trivial
  · cases refused <;> refine quiet_monitored_quotas setup checks representation created selected pairs publicKey challenge reservePackets codec route _ ?_
      before book server beacon aligned result reached <;> trivial

end FamilyDispatch
end Family

omit primitive in
/-- An internally proved per-query invariant lifts through the unchanged adaptive program while retaining the actual source state and monitored World as separate coordinates. No equality of their private states is imposed. -/
theorem attempt_source_program_inv {κ S A : Type} {spec : OracleSpec κ}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (impl : QueryImpl spec (StateT S (OracleComp (EnvEffects n)))) (inv : S → AttemptState n → Prop)
    (each : ∀ query before book, inv before book → ∀ result ∈ support
      (((attemptSource setup codec route (impl query)).run before).run book), inv result.1.2 result.2)
    (work : OracleComp spec A) (before : S) (book : AttemptState n) (prior : inv before book) (result)
    (reached : result ∈ support (((attemptSource setup codec route (simulateQ impl work)).run before).run book)) :
    inv result.1.2 result.2 := by
  change result ∈ support ((simulateQ (attemptEnv setup codec route) ((simulateQ impl work).run before)).run book) at reached
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, support_map] at reached
  obtain ⟨actual, actualRun, rfl⟩ := reached
  have stepInv : ∀ query (current : S × AttemptState n), inv current.1 current.2 → ∀ result ∈ support
      ((((attemptEnv setup codec route).mapStateTBase impl).flattenStateT query).run current), inv result.2.1 result.2.2 := by
    intro query current held result queryRun
    rcases current with ⟨current, currentBook⟩
    rw [QueryImpl.flattenStateT_mapStateTBase_apply_run, support_map] at queryRun
    obtain ⟨inner, called, rfl⟩ := queryRun
    exact each query current currentBook held inner called
  exact OracleComp.simulateQ_run_preserves_inv_of_query _ (fun current : S × AttemptState n => inv current.1 current.2)
    stepInv work (before, book) prior actual actualRun

section Environment
variable (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- The actual indexed low callback retains the source quota invariant through its entry lens and pure archive annotation. The monitored World is retained separately from the zero-root source rendering. -/
theorem annotated_monitored_quotas (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (selectedAccept : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : EA n mlSource KemSK P) (book : AttemptState n)
    (server : ServerCapacity before.entry (book.counts .server))
    (beacon : BeaconCapacity before.entry.beacons selected (book.counts .beacon))
    (aligned : BirthAligned prepared.pairs before.entry.provider.1.keys before.entry.beacons) (result)
    (reached : result ∈ support (((attemptSource setup codec route
      (annotatedA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
        true selectedAccept selected prepared query)).run before).run book)) :
    ServerCapacity result.1.2.entry (result.2.counts .server) ∧
      BeaconCapacity result.1.2.entry.beacons selected (result.2.counts .beacon) ∧
      BirthAligned prepared.pairs result.1.2.entry.provider.1.keys result.1.2.entry.beacons := by
  change result ∈ support ((simulateQ (attemptEnv setup codec route)
    ((annotatedA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
      true selectedAccept selected prepared query).run before)).run book) at reached
  simp only [annotatedA, StateT.run_bind, StateT.run_map, StateT.run_get, StateT.run_modify, pure_bind, map_pure,
    bind_pure_comp] at reached
  simp only [simulateQ_map, StateT.run_map, support_map] at reached
  obtain ⟨served, servedRun, rfl⟩ := reached
  change served ∈ support ((simulateQ (attemptEnv setup codec route)
    ((fun result => (result.1, {before with entry := result.2})) <$>
      (family setup checks representation before.created selected prepared.pairs prepared.publicKey prepared.challenge writer credential
        view failure allocation reserveRegistration reservePeer erased helper (slotOf true)
        (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
          (.inl (before.entry.parsedAccepts, query))) query).run before.entry)).run book) at servedRun
  rw [simulateQ_map, StateT.run_map, support_map] at servedRun
  obtain ⟨actual, actualRun, rfl⟩ := servedRun
  exact family_monitored_quotas setup checks representation before.created selected prepared.pairs prepared.publicKey prepared.challenge
    reservePackets credential view failure allocation reserveRegistration reservePeer erased helper codec route _ query
    before.entry book server beacon aligned actual actualRun

/-- Native command lowering preserves the same internally maintained quota invariant for every supported outcome of the actual hidden environment. -/
theorem step_monitored_quotas (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (selectedAccept : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (query : RegistrationNativeEntropyInterface.EnvSpec.Domain)
    (before : EA n mlSource KemSK P) (book : AttemptState n)
    (server : ServerCapacity before.entry (book.counts .server))
    (beacon : BeaconCapacity before.entry.beacons selected (book.counts .beacon))
    (aligned : BirthAligned prepared.pairs before.entry.provider.1.keys before.entry.beacons) (result)
    (reached : result ∈ support (((attemptSource setup codec route
      (stepA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
        true selectedAccept selected prepared query)).run before).run book)) :
    ServerCapacity result.1.2.entry (result.2.counts .server) ∧
      BeaconCapacity result.1.2.entry.beacons selected (result.2.counts .beacon) ∧
      BirthAligned prepared.pairs result.1.2.entry.provider.1.keys result.1.2.entry.beacons := by
  exact attempt_source_program_inv setup codec route
    (annotatedA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
      true selectedAccept selected prepared)
    (fun current book => ServerCapacity current.entry (book.counts .server) ∧
      BeaconCapacity current.entry.beacons selected (book.counts .beacon) ∧
      BirthAligned prepared.pairs current.entry.provider.1.keys current.entry.beacons)
    (fun low current book held outcome actual => annotated_monitored_quotas setup checks representation selected reservePackets credential
      view failure allocation reserveRegistration reservePeer erased helper codec route selectedAccept prepared low current book
      held.1 held.2.1 held.2.2 outcome actual)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr query.val)) before book ⟨server, beacon, aligned⟩ result reached

end Environment
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.quiet_birth_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.quiet_birth_aligned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.quiet_birth_aligned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_create_core, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.birth_bundle_core]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.quiet_monitored_quotas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.quiet_monitored_quotas

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.quiet_monitored_quotas includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.QuietFootprint.quiet_hidden_attempt_free, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.quiet_up]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.family_monitored_quotas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.family_monitored_quotas

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.family_monitored_quotas includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.finish_monitored_quotas, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.accept_monitored_quotas, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.build_monitored_server_capacity]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_source_program_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_source_program_inv

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_source_program_inv includes [OracleComp.simulateQ_run_preserves_inv_of_query, OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotated_monitored_quotas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotated_monitored_quotas

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.annotated_monitored_quotas includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.family_monitored_quotas]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_monitored_quotas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_monitored_quotas

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.step_monitored_quotas includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempt_source_program_inv]
