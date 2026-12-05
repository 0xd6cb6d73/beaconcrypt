-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceiveJournal
/-! Complete mixed-owner source correspondence retains the original deployment frame logger, whole mutable kernel and exact P/cache poststate. Real source optional failures and refusal stay distinct from the separately accounted selected nonce stop. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournalSource
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry RawCtxSelectedMessageDriver
open AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
abbrev Kernel := RawCtxSelectedMessageReveals.Kernel
variable {P E Metadata : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT S m X) (before : S) :
    (function <$> work) before = (fun result => (function result.1, result.2)) <$> work before :=
  StateT.run_map function work before

/-- Every full raw receive uses the exact current source driver, preserving its complete native owner, actual frame journal and P/cache even when opening or validation refuses. -/
theorem raw_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes)
    (beforeOwner : RawCtxChainOwner.State Kernel Metadata) (previous : P) (before : SourceState) :
    (fun result => ((result.1.1.1.map (Prod.map id
      (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key))), result.1.1.2), result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner source reserve
          prior parent target nonce next sender read (.inr raw) beforeOwner).run []).run previous)).run before =
      (fun result => ((some result.1.1, result.1.2), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve
          (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)))
          (PqxdhDeploymentNative.logged ((RawCtxMixedOwner.ownerImpl sender read (.inr raw)).run
            (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key) beforeOwner)))).run
              (previous, before.cache) := by
  have existing := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.native_source source reserve
    prior parent key target nonce next sender read (.inr raw) beforeOwner previous before
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.Stops, ite_false] at existing
  have mapped := congrArg (fun work => (fun result => ((result.1, ([] : Frames)), result.2)) <$> work) existing
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner,
    StateT.run, map_apply, RawCtxMixedOwner.ownerImpl,
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReceiveJournal.logged,
    simulateQ_map, Functor.map_map] at mapped ⊢
  exact mapped


/-- Sending uses no raw-opening decoder: every fixed decoder preserves the same actual logged native send, even when the owner route supplies its literal dummy frame reader. -/
theorem send_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (plaintext : Pqxdh.Bytes)
    (beforeOwner : RawCtxChainOwner.State Kernel Metadata) (previous : P) (before : SourceState)
    (decode : AdaptiveCtxReceive.RawDecoder)
    (clear : ¬ RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.Stops
      prior parent target nonce next sender (.inl plaintext) beforeOwner before) :
    (fun result => ((result.1.1.1.map (Prod.map id
      (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key))), result.1.1.2), result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode source.crypto key)
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner source reserve
          prior parent target nonce next sender read (.inl plaintext) beforeOwner).run []).run previous)).run before =
      (fun result => ((some result.1.1, result.1.2), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve
          (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)))
          (PqxdhDeploymentNative.logged ((RawCtxMixedOwner.ownerImpl sender read (.inl plaintext)).run
            (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key) beforeOwner)))).run
              (previous, before.cache) := by
  by_cases empty : plaintext.isEmpty = true
  · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner, empty, ite_true,
      RawCtxMixedOwner.ownerImpl, RawCtxSourceSend.sendOwner, RawCtxChainOwner.nativeState,
      StateT.run, PqxdhDeploymentNative.logged_pure, simulateQ_pure]
    rfl
  · let context : RawCtxSourceSend.SealContext := ⟨plaintext, beforeOwner.expectedSender, sender, beforeOwner.associatedData⟩
    have clearSend : ¬ RawCtxSelectedSendCompiler.Stops prior parent target nonce next beforeOwner.kernel context before := by
      simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.Stops,
        Bool.eq_false_iff.mpr empty, false_ne_true, true_and] using clear
    let update := fun reply : Option (ConcreteRatchetKernel × Option RawCtxSourceSend.Encrypted × Frames) =>
      match reply with
      | none => (none, ([] : Frames))
      | some result =>
        (some (result.2.1,
          { RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key) beforeOwner with
            owner := { (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key) beforeOwner).owner with
              kernel := result.1 }}), result.2.2)
    have compiled := congrArg (fun work => (fun result => (update result.1, result.2)) <$> work)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSendJournalNative.source source reserve
        prior parent key target nonce next beforeOwner.kernel context decode previous before clearSend)
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner, empty, Bool.false_eq_true, ite_false,
      RawCtxMixedOwner.ownerImpl, RawCtxSourceSend.sendOwner, RawCtxChainOwner.nativeState,
      StateT.run, map_apply, simulateQ_map, bind_pure_comp,
      PqxdhDeploymentNative.logged_map, Functor.map_map, List.nil_append] at compiled ⊢
    convert compiled using 1
    all_goals congr 1
    all_goals funext result
    all_goals cases result.1.1 <;> rfl

/-- Every complete mixed-owner source callback retains its whole native owner and actual attempted frames. The only extra branch is the separately charged selected nonce stop; source formatting and opening refusal remain ordinary optional replies. -/
theorem owner_source (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (key target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (sender : U64) (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (beforeOwner : RawCtxChainOwner.State Kernel Metadata) (previous : P) (before : SourceState)
    (clear : ¬ RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwner.Stops
      prior parent target nonce next sender query beforeOwner before) :
    (fun result => ((result.1.1.1.map (Prod.map id
      (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key))), result.1.1.2), result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.owner source reserve
          prior parent target nonce next sender read query beforeOwner).run []).run previous)).run before =
      (fun result => ((some result.1.1, result.1.2), result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedNative.native source reserve
          (privateTable prior parent target (RawCtxSelectedMessageKdf.response key nonce next)))
          (PqxdhDeploymentNative.logged ((RawCtxMixedOwner.ownerImpl sender read query).run
            (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key) beforeOwner)))).run
              (previous, before.cache) := by
  cases query with
  | inr raw => exact raw_source source reserve prior parent key target nonce next sender read raw beforeOwner previous before
  | inl plaintext =>
    exact send_source source reserve prior parent key target nonce next sender read plaintext beforeOwner
      previous before (RawCtxUniversalDecoder.decoder read) clear

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournalSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournalSource.raw_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournalSource.raw_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournalSource.send_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournalSource.send_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournalSource.owner_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournalSource.owner_source
