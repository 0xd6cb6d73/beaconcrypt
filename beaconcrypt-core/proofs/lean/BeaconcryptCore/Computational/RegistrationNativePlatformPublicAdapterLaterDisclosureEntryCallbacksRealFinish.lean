-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksGlue
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot
/-! Real coupling of the later-disclosure entry Finish callback with the archival Codex Finish callback.

`codex_finish` identifies the Codex low Finish callback of the ordinal-indexed archival service (`ArchivalIndexedExpand.service` at `.finish owner raw`) under the consistent uniform-root interpreter, run from the Word state restored from an entry state at the memo roots with an arbitrary Word root history, with the memo-side Finish stage of the entry layer (`EntryCallbacksFinish.memoFinish` with the concrete tail Beacon agreement interpreter, on the parsed response packet). After erasing the write-only Word root history (`EntryCallbacksRealAccept.eraseHistory`), the Codex run is the image of the memo run: the reply is the projected memo reply, the Codex Word state is the restoration, at the reached memo roots, of the masked entry state that the memo poststate determines (`EntryCallbacksMemo.glue` at `EntryCallbacksAccept.tailLens`, then `EntryCallbacks.maskEntry`), and the uniform-root cache is the reached memo root cache. The proof unfolds the Codex callback to the changed-root model (`ArchivalIndexedUniformRoot.query`), the raw adapter and the typed Word Finish `ArchivalWordBeaconFree.finish` (`finish_unfold`: the opening native get, the Beacon Finish body on the opened owners and journal, and the final commit), replaces the Finish body by the root-reference Finish client (`ArchivalRootReferenceBeaconFinish.client_source`), flattens it into the Codex body interpreter of `EntryCallbacksRealFinishCodex`, removes the arbitrary start history (`EntryCallbacksRealFinishCodex.program_commutes`), applies the client coupling `EntryCallbacksRealFinishCodex.client_step`, and evaluates the final commit (`commit_step`). The Codex native state keeps its opened owners, journal and token store during the body; the commit installs the body's owners and journal, and the World uniform-accounting masks collapse to the single final mask because the World never reads its uniform counter. The token store restored at the start roots agrees with the one restored at the reached roots because the memo-side Finish keeps every recorded root (`memoFinish_stable`, from `ArchivalRootReferenceDriverMemo.program`, with `ArchivalRootReferenceStoreMemo.restore`). Its only premise is the entry invariant `EntryCallbacksState.WellFormed` of the start state.

`family_real_finish` proves the Finish case of the per-callback coupling target `EntryCallbacks.FamilyReal`: from jointly related entry and Codex states, one Finish callback on each side can be coupled with equal replies and jointly related poststates. The entry run is an image of the memo run (`EntryCallbacksFinish.finish_real`, dropping the entry-oracle counter), the Codex run is an image of the same memo run after history erasure (`codex_finish`), and the generic gluing coupling `EntryCallbacksGlue.relTriple_glue_mono` couples the two; the joint relation of the poststates follows from `EntryCallbacksFinish.finish_wellFormed` with the reached memo and the reached Word root history. Its only hypothesis is the joint relation inside `FamilyReal`. No assumption is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish
open PqxdhServerAuthKeySchedule (Output)
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext MlKemSharedSecret)
open PqxdhCorrelatedExpand (RootOracle)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks (maskEntry)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State WellFormed restore)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAccept (eraseHistory)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf (CodexState)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld (Owners Env BodyState MemoState nativeAt codexAt
  bodyAt)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver (FlatState render flatErase eraseBody flatOf)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

/-- The actual typed Word Finish: the opening native get, the Finish body on the opened owners and journal, and the final commit. -/
theorem finish_unfold (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (packet : Option registration.ResponsePacket) :
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish (n := n) (source := mlSource) (E := E) (KemSK := KemSK)
      setup wire index packet =
      (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (n := n) (source := mlSource) (E := E) (KemSK := KemSK)
        (.inl .get)) >>= fun opened =>
        (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish (Auxiliary := RegistrationServerRoleBackend.State)
          setup wire index packet).run opened.beacons).run (RegistrationWorldAgreementCompiler.erase opened.server.world)) >>=
          fun finished => simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
            (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit finished) := rfl

/-- The memo-side Finish keeps every recorded root of the start memo: the prefix and the post do not touch the memo, and the driver keeps the value of every earlier reference (`ArchivalRootReferenceDriverMemo.program`). -/
theorem memoFinish_stable (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (packet : Option registration.ResponsePacket) (before : MemoState n mlSource KemSK P)
    (valid : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.Valid hmac before.1)
    (result : RustM (Option Pqxdh.Bytes) × MemoState n mlSource KemSK P)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.memoFinish hmac old
      setup wire index packet).run before)) :
    ∀ key, key ∈ before.1.used → result.2.1.roots key = before.1.roots key := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.memoFinish at supported
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.client_run, mem_support_bind_iff] at supported
  obtain ⟨first, prefixed, rest⟩ := supported
  have kept : first.2.1 = before.1 := by
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.memoHandler, StateT.run, support_map,
      Set.mem_image] at prefixed
    obtain ⟨actual, _, same⟩ := prefixed
    rw [← same]
  rcases before with ⟨memo0, tail0⟩
  rcases first with ⟨prepared, memo1, tail1⟩
  simp only at kept valid ⊢
  subst kept
  cases prepared with
  | finished reply =>
    simp only [support_pure, Set.mem_singleton_iff] at rest
    subst rest
    intro key _
    rfl
  | authenticated owner oneTime authenticated =>
    simp only [mem_support_bind_iff] at rest
    obtain ⟨middle, driven, posted⟩ := rest
    have driverKept := RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.program hmac (old owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated) (memo1, tail1) middle valid driven
    have postKept : result.2.1 = middle.2.1 := by
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.memoHandler, StateT.run, support_map,
        Set.mem_image] at posted
      obtain ⟨actual, _, same⟩ := posted
      rw [← same]
    intro key recorded
    rw [postKept]
    exact (driverKept.2 key recorded).2

/-- The Codex state after the final Beacon commit: owners and journal of the body are installed into the current native state. -/
def commitWord (owners : Owners mlSource) (environment : Env) (state : CodexState n mlSource KemSK P) : CodexState n mlSource KemSK P :=
  ((((RegistrationNativeKemServerState.mask { RegistrationNativeKemServerState.mask state.1.1.1 with
      beacons := owners,
      server := { (RegistrationNativeKemServerState.mask state.1.1.1).server with
        world := RegistrationWorldAgreementCompiler.join environment
          (RegistrationNativeKemServerState.mask state.1.1.1).server.world.world.1 } }), state.1.1.2), state.1.2), state.2)

private theorem map_congr_support {α β : Type} (work : ProbComp α) {first second : α → β}
    (same : ∀ value ∈ support work, first value = second value) : first <$> work = second <$> work := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact bind_congr_of_forall_mem_support work fun value supported => by rw [Function.comp_apply, same value supported]; rfl

/-- The Codex Finish result read off a final flattened body state: the projected reply, the committed Word state with its write-only root history erased, and the uniform-root cache. -/
def finalOf (result : RustM (Option Pqxdh.Bytes) × FlatState n mlSource KemSK P) :
    (Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource)
      (P := P) (KemSK := KemSK)) × RootOracle.QueryCache :=
  ((RegistrationNativeRawAdapter.resultOption result.1,
      eraseHistory (commitWord result.2.2.1 result.2.2.2.1 result.2.2.2.2).1),
    (commitWord result.2.2.1 result.2.2.2.1 result.2.2.2.2).2)

private theorem restore_of_erase (roots : Roots) (entry : State n mlSource KemSK P)
    (word : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK))
    (same : eraseHistory word = restore roots [] entry) : word = restore roots word.2.2 entry := by
  rcases word with ⟨native, provider, trace⟩
  simp only [eraseHistory, restore, Prod.mk.injEq, and_true] at same ⊢
  exact same

section Family
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

local notation "amb" => RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient setup checks wire route representation
  created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

section Service
variable (candidate : MlKemSharedSecret) (exposed : Bool)
local notation "SERVICE" => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service (n := n)
  (mlSource := mlSource) (P := P) setup checks
  representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
  reserveRegistration reservePeer erased helper candidate exposed

/-- The opening native get of the Codex Finish returns and stores the masked native state. -/
theorem get_step (state : CodexState n mlSource KemSK P) :
    (simulateQ SERVICE (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (n := n) (source := mlSource) (E := E)
      (KemSK := KemSK) (.inl .get))).run state =
      pure (RegistrationNativeKemServerState.mask state.1.1.1,
        (((RegistrationNativeKemServerState.mask state.1.1.1, state.1.1.2), state.1.2), state.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service,
    RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure]

/-- The final Codex commit installs the body owners and journal. -/
theorem commit_step {Value : Type} (body : (Value × Owners mlSource) × Env) (state : CodexState n mlSource KemSK P) :
    (simulateQ SERVICE (simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
      (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit (n := n) (source := mlSource) (E := E) body))).run state =
      pure (body.1.1, commitWord body.1.2 body.2 state) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service,
    RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure]
  rfl

end Service

/-- The fixed candidate of the changed-root model; the uniform-root execution never reads it. -/
private def zeroCandidate : MlKemSharedSecret := List.Vector.replicate 32 0

theorem codex_finish (selectedAccept ordinal owner : Nat) (raw : Slice U8)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK))
    (before : State n mlSource KemSK P) (prior : WellFormed setup.source setup.hmac memo before) :
    Prod.map (Prod.map id eraseHistory) id <$>
      (simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl
        ((RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks amb selected pairs publicKey challenge
          selectedAccept (.inl (ordinal, .inl (.inr (.finish owner raw))))).run (restore memo.roots history before))).run memo.cache =
    (fun result => ((RegistrationNativeRawAdapter.resultOption result.1,
        restore result.2.1.roots [] (maskEntry
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue setup.source
            RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before memo result.2))),
      result.2.1.cache)) <$>
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.memoFinish setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey challenge
        (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
          (.inl (ordinal, .inl (.inr (.finish owner raw))))))
      setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
      (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))).run
      (memo, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot.query setup checks amb selected pairs publicKey challenge zeroCandidate
    selectedAccept]
  simp only [RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.plain, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word,
      QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word, RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter,
      RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter, simulateQ_map,
      RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler]
  generalize hexposed : RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
    (.inl (ordinal, .inl (.inr (.finish owner raw)))) = exposed
  generalize hpacket : RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = packet
  rw [finish_unfold]
  change Prod.map (Prod.map id eraseHistory) id <$> (fun result => ((result.1, result.2.1), result.2.2)) <$>
    (RegistrationNativeRawAdapter.resultOption <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service (n := n) (mlSource := mlSource)
        (P := P) setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view
        failure allocation reserveRegistration reservePeer erased helper zeroCandidate exposed) _).run
      (restore memo.roots history before, memo.cache) = _
  rw [StateT.run_map, simulateQ_bind, StateT.run_bind, get_step, pure_bind, simulateQ_bind, StateT.run_bind,
    ← RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client_source setup
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner packet memo.roots]
  have body : ∀ (owners : Owners mlSource) (environment : Env) (state : CodexState n mlSource KemSK P),
      (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptLeaf.service (n := n)
        (mlSource := mlSource) (P := P) setup checks representation created selected pairs publicKey challenge wire route reserveFrame
        writer credential view failure allocation reserveRegistration reservePeer erased helper zeroCandidate exposed)
        (((Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.source (n := n)
          (mlSource := mlSource) (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) setup
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner packet)
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run memo.roots).run owners).run
          environment)).run state =
      (fun result => (((result.1, result.2.2.1), result.2.2.2.1), result.2.2.2.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.flat setup checks representation
          created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
          reserveRegistration reservePeer erased helper zeroCandidate exposed owner packet)
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run (memo.roots, (owners, (environment, state))) := by
    intro owners environment state
    rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.flat,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.flatOf_program,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.wordRun_run, Functor.map_map,
      Functor.map_map, StateT.run_map, StateT.run_map, simulateQ_map, StateT.run_map]
  rw [body, bind_map_left]
  simp only [commit_step]
  rw [bind_pure_comp, Functor.map_map, Functor.map_map, Functor.map_map]
  have commuted := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.program_commutes setup checks
    representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
    reserveRegistration reservePeer erased helper zeroCandidate exposed owner packet
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
    (memo.roots, ((RegistrationNativeKemServerState.mask (restore memo.roots history before).1.1).beacons,
      (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask (restore memo.roots history before).1.1).server.world,
        (((RegistrationNativeKemServerState.mask (restore memo.roots history before).1.1, (restore memo.roots history before).1.2),
          (restore memo.roots history before).2), memo.cache))))
  have coupled := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.client_step setup checks
    representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
    reserveRegistration reservePeer erased helper zeroCandidate exposed owner packet
    (RegistrationNativeKemServerState.mask (restore memo.roots history before).1.1)
    (memo, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before)
  have rendered : finalOf <$> (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.flat setup
      checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
      reserveRegistration reservePeer erased helper zeroCandidate exposed owner packet)
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run
      (memo.roots, ((RegistrationNativeKemServerState.mask (restore memo.roots history before).1.1).beacons,
        (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask (restore memo.roots history before).1.1).server.world,
          (((RegistrationNativeKemServerState.mask (restore memo.roots history before).1.1, (restore memo.roots history before).1.2),
            (restore memo.roots history before).2), memo.cache)))) =
      finalOf <$> (Prod.map id (render (RegistrationNativeKemServerState.mask (restore memo.roots history before).1.1)) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.memoFinish setup.hmac
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey
            challenge exposed)
          setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner packet).run
          (memo, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before)) := by
    have historyFree : finalOf <$> (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.flat setup
        checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure
        allocation reserveRegistration reservePeer erased helper zeroCandidate exposed owner packet)
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run
        (memo.roots, ((RegistrationNativeKemServerState.mask (restore memo.roots history before).1.1).beacons,
          (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask (restore memo.roots history before).1.1).server.world,
            (((RegistrationNativeKemServerState.mask (restore memo.roots history before).1.1, (restore memo.roots history before).1.2),
              (restore memo.roots history before).2), memo.cache)))) =
        finalOf <$> (Prod.map id flatErase <$> (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.flat setup
          checks representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure
          allocation reserveRegistration reservePeer erased helper zeroCandidate exposed owner packet)
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run
          (memo.roots, ((RegistrationNativeKemServerState.mask (restore memo.roots history before).1.1).beacons,
            (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask (restore memo.roots history before).1.1).server.world,
              (((RegistrationNativeKemServerState.mask (restore memo.roots history before).1.1, (restore memo.roots history before).1.2),
                (restore memo.roots history before).2), memo.cache))))) := by
      rw [Functor.map_map]
      rfl
    rw [historyFree, commuted]
    exact (congrArg (fun run => finalOf <$> run) coupled).symm
  refine Eq.trans rendered ?_
  rw [Functor.map_map]
  apply map_congr_support
  intro result supported
  have stable := memoFinish_stable setup.hmac
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey challenge
      exposed) setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner packet
    (memo, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before) prior.1 result supported
  have restored := RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.restore memo result.2.1
    (fun _ : Unit => (maskEntry (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue setup.source
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before memo result.2)).world)
    (maskEntry (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue setup.source
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before memo result.2)).front
    (by exact prior.2.2.1) stable
  have target : restore result.2.1.roots [] (maskEntry (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue
      setup.source RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before memo result.2)) =
      restore memo.roots [] (maskEntry (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue
        setup.source RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before memo result.2)) := by
    simp only [restore, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.restore, restored]
  rw [target]
  rfl

/-- The Finish case of the per-callback coupling target `EntryCallbacks.FamilyReal`: from jointly related entry and Codex states, one Finish callback on each side can be coupled with equal replies and jointly related poststates. -/
theorem family_real_finish (selectedAccept owner : Nat) (raw : Slice U8) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.FamilyReal (n := n) setup checks representation created selected
      pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased
      helper selectedAccept (.inl (.inr (.finish owner raw))) := by
  intro ordinal before state codex cache joint
  obtain ⟨memo, history, prior, codexState, tabled, cached⟩ := joint
  simp only at codexState cached tabled
  subst codexState cached
  rcases state with ⟨table, count⟩
  simp only at tabled
  subst tabled
  have codexEq := codex_finish setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
    credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept ordinal owner raw memo history before
    prior
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family]
  have real := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_real setup.hmac
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey challenge
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
        (.inl (ordinal, .inl (.inr (.finish owner raw))))))
    setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
    (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)) memo before count
    prior.2.1
  refine RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksGlue.relTriple_glue_mono
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.memoFinish setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey challenge
        (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
          (.inl (ordinal, .inl (.inr (.finish owner raw))))))
      setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
      (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))).run
      (memo, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before)) _ _
    (fun result => ((RegistrationNativeRawAdapter.resultOption result.1,
      maskEntry (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue setup.source
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before memo result.2)),
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.table setup.source result.2.1.cache))
    (fun entry => (entry.1, entry.2.1))
    (fun result => ((RegistrationNativeRawAdapter.resultOption result.1, restore result.2.1.roots [] (maskEntry
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.glue setup.source
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before memo result.2))),
      result.2.1.cache))
    (Prod.map (Prod.map id eraseHistory) id) ?_ codexEq ?_
  · have mapped := congrArg (fun run => (fun result => ((RegistrationNativeRawAdapter.resultOption result.1.1, maskEntry result.1.2),
      result.2)) <$> run) real
    simp only [Functor.map_map, Prod.map, id_eq] at mapped
    simp only [StateT.run_map, simulateQ_map,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.finishCallback_run, Functor.map_map]
    exact mapped
  · intro result supported entry word sameEntry sameWord
    rcases entry with ⟨⟨entryReply, entryState⟩, ⟨entryTable, entryCount⟩⟩
    simp only [Prod.mk.injEq] at sameEntry
    obtain ⟨⟨replied, stated⟩, tableSame⟩ := sameEntry
    subst replied stated tableSame
    have replied := congrArg (fun current => current.1.1) sameWord
    have restored := restore_of_erase result.2.1.roots _ word.1.2 (congrArg (fun current => current.1.2) sameWord)
    have cacheSame := congrArg Prod.snd sameWord
    simp only [Prod.map, id_eq] at replied cacheSame
    refine ⟨replied.symm, result.2.1, word.1.2.2.2, ?_, restored, rfl, cacheSame⟩
    exact RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.wellFormed_world setup.source setup.hmac result.2.1 _ _
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_wellFormed setup.source setup.hmac _ setup _ owner
        _ memo before result prior supported)

end Family
#guard_full_output_values codex_finish includes [RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot.query,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client_source,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.client_step,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishCodex.program_commutes,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishDriver.drive_step,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.prepare_tracks,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinishWorld.post_tracks,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.program_ast_source,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.program,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.restore,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.client_run,
  RegistrationNativeKemWorldEffects.effects_input, RegistrationNativeKemWorldUniform.sampled_mask,
  RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish,
  RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit]
#guard_full_output_values family_real_finish includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_real,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finish_wellFormed, codex_finish,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksGlue.relTriple_glue,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.wellFormed_world]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.finish_unfold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.finish_unfold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.memoFinish_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.memoFinish_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.commitWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.commitWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.finalOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.finalOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.get_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.get_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.commit_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.commit_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.codex_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.codex_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.family_real_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish.family_real_finish

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealFinish
