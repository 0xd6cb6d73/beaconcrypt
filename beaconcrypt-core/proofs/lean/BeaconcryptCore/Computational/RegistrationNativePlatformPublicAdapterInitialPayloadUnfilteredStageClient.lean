-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal
/-! The actual key-free selected client under unfiltered source sealing reaches the literal source suffix and writer at every nonce. Original external probability work and native platform state retain their complete charged source effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageClient
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (ctx)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger (external)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal (externalSource)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate evaluate_hom)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post fromRecord)
variable {n : Nat} {P A : Type}

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- Actual external source probability work is unchanged by unfiltering selected seal admission. -/
theorem external_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : StateT P ProbComp A) (before : P × State n) :
    (evaluate (ctx decode crypto key) (external work)).run before = (externalSource work).run before := by
  have publicWork := RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.coins (work.run before.1)
  have noSeal := IsQueryBoundP.of_imp (fun query (selected : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.IsSeal query) => by
    rcases query with ((coin | (hash | input)) | raw) | known
    · exact False.elim selected
    · exact False.elim selected
    · exact True.intro
    · exact False.elim selected
    · exact False.elim selected) publicWork
  have same := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.program_nonseal (n := n) decode crypto key
    (simulateQ PqxdhServerAuthCtxAmbient.coin (work.run before.1)) noSeal
  have point := congrArg (fun operation => operation.run before.2) same
  have mapped := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2)))) point
  have original := RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.external_source decode crypto key work before
  simpa only [evaluate, external, StateT.run] using mapped.trans original

private theorem client_body
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput) :
    RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer post placeholder input =
      (do let reply ← StateT.lift (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall input)
          match reply with
          | none => pure none
          | some sealed => some <$> external (fromRecord writer (post.pending placeholder) sealed)) := by
  funext before
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client,
    StateT.run, StateT.monad_bind_def, StateT.bind, lift_apply, bind_map_left]
  apply bind_congr
  intro reply
  cases reply with
  | none => rfl
  | some sealed => simp only [external, map_apply, simulateQ_map]; rfl

/-- The selected source seal keeps its entire operational journal and native platform coordinate at every nonce. -/
theorem lifted_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (input : CtxSealInput) (before : P × State n) :
    (evaluate (ctx decode crypto key)
      (StateT.lift (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall input))).run before =
      Prod.map some id <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.liftedSeal crypto key input).run before := by
  have actual := congrArg (Functor.map (fun result => (result.1, (before.1, result.2))))
    (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.sealing_source decode crypto key input before.2)
  simpa only [evaluate, lift_apply, RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.liftedSeal,
    simulateQ_map, map_apply, StateT.run, Functor.map_map, Prod.map, id_eq] using actual

/-- The complete key-free seal/writer under the unfiltered source component is the actual native suffix on every nonce, with all writer failures and divergence retained. -/
theorem pending_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (plaintext : Slice U8) (placeholder : ratchet.RatchetMaterial)
    (before : P × State n) :
    (evaluate (ctx decode source.crypto (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending))
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer (Post.ofPending pending) placeholder
        (RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.input pending plaintext))).run before =
      (fun result => (some result.1, result.2)) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.suffix source writer pending plaintext).run before := by
  rw [client_body, (evaluate_hom _).map_bind]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.suffix
  simp only [StateT.run_bind, map_bind]
  rw [lifted_source]
  simp only [bind_map_left, Prod.map, id_eq]
  apply bind_congr
  intro result
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord_post]
  simp only [(evaluate_hom _).map_map, StateT.run_map]
  rw [external_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageClient.external_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageClient.external_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageClient.lifted_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageClient.lifted_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageClient.pending_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageClient.pending_source
