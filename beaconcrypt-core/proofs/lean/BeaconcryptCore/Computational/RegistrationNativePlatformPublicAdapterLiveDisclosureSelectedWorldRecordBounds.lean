-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld
/-! Actual ongoing opaque record callbacks make at most one CTX component call and no direct uniform request when using the closure's internal Unit reservation. Private derivation lookups retain their separate source allowance of one per send and at most 51 per receive; that receive allowance is not a public hash bill. Writer attempts, optional format refusal and selected nonce stopping remain in the bounded tree. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open AdaptiveCtxDynamicKnownBounds (UniformRoute)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
open RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld (reserve)
variable {Metadata : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT S m X) (before : S) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before :=
  StateT.run_map project work before

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) : (StateT.lift work) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem after_static (reply : Option (Option RawCtxSourceSend.Encrypted × Frames)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.after
      (reserve (P := Unit) (E := Unit)) reply = pure reply := by
  cases reply with
  | none => rfl
  | some result =>
    rcases result with ⟨ciphertext, frames⟩
    cases ciphertext <;>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.after,
        RegistrationNativePlatformOrdinaryGate.gate, reserve, pure_bind, map_pure]

/-- The closure's internal reservation adds no primitive query and preserves every actual attempted frame and both optional source results. -/
theorem seal_static (crypto : Pqxdh.Crypto)
    (pending : RawCtxInterpretedSend.Seal RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.sealing crypto
      (reserve (P := Unit) (E := Unit)) pending).run () =
      (fun reply => (reply, ())) <$> RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.sealing
        crypto CborRawCanonicalBuild.canonicalWriter pending := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.sealing,
    StateT.run, after_static, pure_apply, simulateQ_pure, bind_pure_comp]

/-- The complete actual journaled source seal has at most one component call and zero direct uniform requests, regardless of selected-nonce or writer refusal. -/
theorem sealing (crypto : Pqxdh.Crypto)
    (pending : RawCtxInterpretedSend.Seal RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.sealing crypto
      (reserve (P := Unit) (E := Unit)) pending).run ()).IsTotalQueryBound 1 ∧
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.sealing crypto
      (reserve (P := Unit) (E := Unit)) pending).run ()).IsQueryBoundP UniformRoute 0 := by
  have total := RawCtxSelectedSendCompiler.sealing_queries crypto CborRawCanonicalBuild.canonicalWriter pending
  have uniform := (RawCtxSelectedSealConsumer.sealing_bills crypto CborRawCanonicalBuild.canonicalWriter pending).2.2.2
  rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.sealing_erase] at total uniform
  simpa only [seal_static, IsTotalQueryBound, isQueryBoundP_map_iff, isQueryBound_map_iff] using And.intro total uniform

/-- The actual full source send and attempted-frame driver has one possible component call and no direct randomness, including exhaustion and ordinary optional failures. -/
theorem send (crypto : Pqxdh.Crypto) (prior : Prior) (parent : Option Entry) (target : RootOutput)
    (nonce : NonceOutput) (next : RootOutput) (kernel : RawCtxSelectedMessageReveals.Kernel)
    (context : RawCtxSourceSend.SealContext) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.send crypto
      (reserve (P := Unit) (E := Unit)) prior parent target nonce next kernel context).run ()).IsTotalQueryBound 1 ∧
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.send crypto
      (reserve (P := Unit) (E := Unit)) prior parent target nonce next kernel context).run ()).IsQueryBoundP UniformRoute 0 := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournal.send
  cases begun : RawCtxInterpretedSend.normalBegin kernel context with
  | exhausted entry actual => exact ⟨by trivial, by trivial⟩
  | requested pending =>
    dsimp only
    simpa only [StateT.run, map_apply, IsTotalQueryBound, isQueryBoundP_map_iff, isQueryBound_map_iff] using sealing crypto
      (RawCtxInterpretedSend.ready pending (RawCtxSelectedSendCompiler.deriveValue prior parent target nonce next pending.request))

private theorem receive_uniform (prior : Prior) (parent : Option Entry) (target : RootOutput)
    (nonce : NonceOutput) (next : RootOutput) (read : RawCtxReceive.FrameDecoder) (expected : U64)
    (kernel : RawCtxSelectedMessageReveals.Kernel) (sequence : U64) (context : RawCtxWholeOwner.OpenContext) :
    (RawCtxSelectedReceiveCompiler.receive prior parent target nonce next read expected kernel sequence context).IsQueryBoundP UniformRoute 0 := by
  unfold RawCtxSelectedReceiveCompiler.receive
  apply (isQueryBoundP_false _ 0).simulateQ_of_step
  · intro query impossible
    exact False.elim impossible
  · intro query _
    cases query with
    | inl address => trivial
    | inr pending => exact (RawCtxSelectedOpenConsumer.service_other 0 read expected pending).2

/-- Malformed, cached and future raw receives all use no explicit uniform query; their complete current source opening and finish remain present. -/
theorem raw_uniform (prior : Prior) (parent : Option Entry) (target : RootOutput)
    (nonce : NonceOutput) (next : RootOutput) (read : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes)
    (owner : RawCtxChainOwner.State RawCtxSelectedMessageReveals.Kernel Metadata) :
    (RawCtxSelectedReceiveCompiler.raw prior parent target nonce next read bytes owner).IsQueryBoundP UniformRoute 0 := by
  unfold RawCtxSelectedReceiveCompiler.raw RawCtxChainOwner.rawReceive
  simp only [StateT.run]
  split
  · trivial
  · split
    · trivial
    · split
      · simp only [RawCtxSelectedReceiveCompiler.calls, bind_pure_comp, isQueryBoundP_map_iff]
        exact receive_uniform prior parent target nonce next read _ owner.kernel _ _
      · trivial

/-- Both complete current mixed-owner callbacks retain the one-component-call and zero-direct-randomness allowances with the actual frame journal and optional stop. -/
theorem owner (source : FixedHkdfSha512NoSaltSource) (prior : Prior) (parent : Option Entry) (target : RootOutput)
    (nonce : NonceOutput) (next : RootOutput) (sender : U64) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (before : RawCtxChainOwner.State RawCtxSelectedMessageReveals.Kernel Metadata)
    (past : Frames) :
    (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner source
      (reserve (P := Unit) (E := Unit)) prior parent target nonce next sender read query before).run past).run ()).IsTotalQueryBound 1 ∧
    (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner source
      (reserve (P := Unit) (E := Unit)) prior parent target nonce next sender read query before).run past).run ()).IsQueryBoundP UniformRoute 0 := by
  cases query with
  | inl plaintext =>
    by_cases empty : plaintext.isEmpty = true
    · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner, empty,
        ite_true, StateT.run_pure]
      exact ⟨by trivial, by trivial⟩
    · simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner, empty,
        Bool.false_eq_true, ite_false, StateT.run, map_apply, IsTotalQueryBound, isQueryBoundP_map_iff, isQueryBound_map_iff] using
        send source.crypto prior parent target nonce next before.kernel
          ⟨plaintext, before.expectedSender, sender, before.associatedData⟩
  | inr bytes =>
    have total := RawCtxSelectedReceiveCompiler.raw_queries prior parent target nonce next read bytes before
    have uniform := raw_uniform prior parent target nonce next read bytes before
    simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.owner, StateT.run, map_apply,
      lift_apply, bind_pure_comp, IsTotalQueryBound, isQueryBoundP_map_iff, isQueryBound_map_iff] using And.intro total uniform

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds.seal_static' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds.seal_static

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds.sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds.sealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds.send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds.send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds.raw_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds.raw_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds.owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecordBounds.owner
