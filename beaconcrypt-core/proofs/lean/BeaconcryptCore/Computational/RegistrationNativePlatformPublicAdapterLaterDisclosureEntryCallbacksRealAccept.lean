-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksGlue
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot
/-! Real coupling of the later-disclosure entry Accept callback with the archival Codex Accept callback.

`codex_accept` identifies the Codex low Accept callback of the ordinal-indexed archival service (`ArchivalIndexedExpand.service` at `.accept raw`) under the consistent uniform-root interpreter, run from the Word state restored from an entry state at the memo roots with an arbitrary Word root history, with the memo-side Accept stage of the entry layer (`EntryCallbacksAccept.memoAccept` with the concrete tail agreement interpreter). After erasing the write-only Word root history (`eraseHistory`), the Codex run equals the raw-parse match of the memo run: a malformed Init packet is refused with no effect on either side; otherwise the reply is the projected memo reply and the Codex Word state is the restoration, at the reached memo roots, of the masked entry state that the memo poststate determines (`EntryCallbacksAccept.joint`), with the reached memo root cache as uniform-root cache. The proof unfolds the Codex callback to the changed-root model (`ArchivalIndexedUniformRoot.query`), the raw adapter and the Word Accept, replaces the Word Accept by the root-reference Current client (`ArchivalRootReferenceCurrent.typedAccept_source`), and composes the history commutation and the leafwise, driver and structural couplings of the helper modules `RealAcceptCommute`, `RealAcceptLeaf`, `RealAcceptDriver` and `RealAcceptCodex`. The World uniform-accounting masks applied by the Codex ambient after every native leaf collapse to the single final `maskEntry` because the World never reads its uniform counter (`RealAcceptCommute.begin_commutes`). Its only premise is the entry invariant `EntryCallbacksState.WellFormed` of the start state.

`family_real_accept` proves the Accept case of the per-callback coupling target `EntryCallbacks.FamilyReal`: from jointly related entry and Codex states, one Accept callback on each side can be coupled with equal replies and jointly related poststates. The entry run is an image of the memo run (`EntryCallbacksAccept.accept_real`, dropping the entry-oracle counter), the Codex run is an image of the same memo run after history erasure (`codex_accept`), and the generic gluing coupling `EntryCallbacksGlue.relTriple_glue_mono` couples the two; the joint relation of the poststates follows from `EntryCallbacksAccept.accept_wellFormed` with the reached memo and the reached Word root history. Its only hypothesis is the joint relation inside `FamilyReal`. No assumption is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAccept
open PqxdhServerAuthKeySchedule (Output)
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext MlKemSharedSecret)
open PqxdhCorrelatedExpand (RootOracle)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks (maskEntry)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State WellFormed restore)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

/-- History erasure on the Codex Word state: the write-only Word root trace is reset. -/
def eraseHistory (word : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource)
    (P := P) (KemSK := KemSK)) :
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK) :=
  (word.1, (word.2.1, []))

/-- The fixed candidate of the changed-root model; the uniform-root execution never reads it. -/
private def candidate : MlKemSharedSecret := List.Vector.replicate 32 0

/-- Erasing the history of a restored Word state restores with empty history. -/
theorem eraseHistory_restore (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK)) (entry : State n mlSource KemSK P) :
    eraseHistory (restore roots history entry) = restore roots [] entry := rfl

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (function : A → B) (work : StateT S m A)
    (before : S) : (function <$> work).run before = Prod.map function id <$> work.run before := StateT.run_map function work before

private theorem restore_of_erase (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (entry : State n mlSource KemSK P)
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

/-- The Codex low Accept under the uniform-root service, after erasing the write-only Word root history, is the raw-parse match of the memo-side Accept stage restored at the reached memo roots and post-masked. -/
theorem codex_accept (selectedAccept ordinal : Nat) (raw : Slice U8)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK))
    (before : State n mlSource KemSK P) (prior : WellFormed setup.source setup.hmac memo before) :
    Prod.map (Prod.map id eraseHistory) id <$>
      (simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl
        ((RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks amb selected pairs publicKey challenge
          selectedAccept (.inl (ordinal, .inl (.inr (.accept raw))))).run (restore memo.roots history before))).run memo.cache =
    match RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
    | none => pure ((none, restore memo.roots [] before), memo.cache)
    | some packet =>
        (fun result => ((RegistrationNativeRawAdapter.resultOption result.1,
            restore result.2.1.roots [] (maskEntry
              (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.joint setup.source before memo result.2))),
          result.2.1.cache)) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.memoAccept setup.hmac
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks representation
            created.seed selected pairs publicKey challenge
            (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
              (.inl (ordinal, .inl (.inr (.accept raw))))))
          before.front setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
          route mlSource.verify reserveRegistration packet).run
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.start before memo) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot.query setup checks amb selected pairs publicKey challenge candidate
    selectedAccept]
  rcases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with _ | packet
  · simp only [RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.plain, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word,
      QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word, RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter,
      RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter, parsed, simulateQ_pure,
      StateT.run_pure, map_pure]
    rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.plain, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word,
      QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word, RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter,
      RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter, parsed, simulateQ_map,
      RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler]
    rw [← RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept_source checks packet memo.roots,
      map_apply, simulateQ_map, map_apply, simulateQ_mapStateTBase_run_eq_map_flattenStateT]
    have commuted := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.program_commutes setup checks
      representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
      reserveRegistration reservePeer erased helper candidate
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
        (.inl (ordinal, .inl (.inr (.accept raw)))))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)
      (memo.roots, (restore memo.roots history before, memo.cache))
    have coupled := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.typedAccept_step setup checks
      representation created selected pairs publicKey challenge wire route reserveFrame writer credential view failure allocation
      reserveRegistration reservePeer erased helper candidate
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
        (.inl (ordinal, .inl (.inr (.accept raw)))))
      before.front packet memo (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before) prior.1 prior.2.2.1
    have key := commuted.trans coupled.symm
    have mapped := congrArg (fun run => (fun result => ((RegistrationNativeRawAdapter.resultOption result.1, result.2.2.1), result.2.2.2)) <$>
      run) key
    simp only [Functor.map_map] at mapped ⊢
    exact mapped

/-- The Accept case of the per-callback coupling target `EntryCallbacks.FamilyReal`: from jointly related entry and Codex states, one Accept callback on each side can be coupled with equal replies and jointly related poststates. -/
theorem family_real_accept (selectedAccept : Nat) (raw : Slice U8) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.FamilyReal (n := n) setup checks representation created selected
      pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased
      helper selectedAccept (.inl (.inr (.accept raw))) := by
  intro ordinal before state codex cache joint
  obtain ⟨memo, history, prior, codexState, tabled, cached⟩ := joint
  simp only at codexState cached tabled
  subst codexState cached
  rcases state with ⟨table, count⟩
  simp only at tabled
  subst tabled
  have codexEq := codex_accept setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
    credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept ordinal raw memo history before prior
  rcases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with _ | packet
  · simp only [parsed] at codexEq
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family, parsed]
    refine RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksGlue.relTriple_glue_mono (pure ()) _ _
      (fun _ => ((none, before), (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.table setup.source memo.cache,
        count))) id (fun _ => ((none, restore memo.roots [] before), memo.cache)) (Prod.map (Prod.map id eraseHistory) id) ?_ ?_ ?_
    · simp only [StateT.run_pure, simulateQ_pure, map_pure, id_eq]
    · rw [codexEq, map_pure]
    · intro _ _ entry word sameEntry sameWord
      simp only [id_eq] at sameEntry
      subst sameEntry
      have replied : word.1.1 = none := congrArg (fun current => current.1.1) sameWord
      have restored := restore_of_erase memo.roots before word.1.2 (congrArg (fun current => current.1.2) sameWord)
      have cacheSame : word.2 = memo.cache := congrArg Prod.snd sameWord
      exact ⟨replied.symm, memo, word.1.2.2.2, prior, restored, rfl, cacheSame⟩
  · simp only [parsed] at codexEq
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family, parsed]
    have real := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_real setup.source setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks representation created.seed
        selected pairs publicKey challenge
        (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
          (.inl (ordinal, .inl (.inr (.accept raw))))))
      setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route mlSource.verify
      reserveRegistration packet memo before count prior.2.1
    refine RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksGlue.relTriple_glue_mono
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.memoAccept setup.hmac
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks representation
            created.seed selected pairs publicKey challenge
            (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
              (.inl (ordinal, .inl (.inr (.accept raw))))))
          before.front setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
          route mlSource.verify reserveRegistration packet).run
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.start before memo)) _ _
      (fun result => ((RegistrationNativeRawAdapter.resultOption result.1,
        maskEntry (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.joint setup.source before memo result.2)),
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.table setup.source result.2.1.cache))
      (fun entry => (entry.1, entry.2.1))
      (fun result => ((RegistrationNativeRawAdapter.resultOption result.1, restore result.2.1.roots [] (maskEntry
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.joint setup.source before memo result.2))),
        result.2.1.cache))
      (Prod.map (Prod.map id eraseHistory) id) ?_ codexEq ?_
    · have mapped := congrArg (fun run => (fun result => ((RegistrationNativeRawAdapter.resultOption result.1.1, maskEntry result.1.2),
        result.2)) <$> run) real
      simp only [Functor.map_map, Prod.map, id_eq] at mapped
      simp only [StateT.run_map, simulateQ_map,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.acceptCallback_run, Functor.map_map]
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
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_wellFormed setup.source setup.hmac _ setup _ route
          mlSource.verify reserveRegistration packet memo before result prior supported)

end Family

#guard_full_output_values codex_accept includes [RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot.query,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept_source,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.typedAccept_step,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCodex.program_commutes,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptDriver.drive_step,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource.program_ast_source,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driver_source,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.native_retain,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAcceptCommute.begin_commutes,
  RegistrationNativeKemWorldUniform.sampled_mask, RegistrationWorldAuthentication.begin]
#guard_full_output_values family_real_accept includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_real,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.accept_wellFormed, codex_accept,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksGlue.relTriple_glue,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.wellFormed_world]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAccept.eraseHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAccept.eraseHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAccept.eraseHistory_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAccept.eraseHistory_restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAccept.codex_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAccept.codex_accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAccept.family_real_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAccept.family_real_accept

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealAccept
