-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordLineage
/-! Original cached and future receive publication preserves the internally derived receive-chain class. Refusals retain the original entry; successful future publication installs the actual prepared final chain. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)

/-- Every successful original cached publication keeps the entry receive-chain class, including both range refusals. -/
theorem record_cached_publication_initial_chain (entry : Kernel)
    (pending : PreparedCachedReceive) (result : Kernel)
    (observed : publish_cached_receive entry pending = .ok result) :
    initialReceiveLineage result = initialReceiveLineage entry := by
  unfold publish_cached_receive at observed
  rcases record_rust_bind_success _ _ _ observed with ⟨targetIndex, targetOk, observed⟩
  rcases record_rust_bind_success _ _ _ observed with ⟨lastIndex, lastOk, observed⟩
  rcases record_rust_bind_success _ _ _ observed with ⟨capacity, capacityOk, observed⟩
  split at observed
  · cases observed
    rfl
  · split at observed
    · cases observed
      rfl
    · split at observed
      · rcases record_rust_bind_success _ _ _ observed with ⟨⟨slot, putBack⟩, slotOk, observed⟩
        rcases record_rust_bind_success _ _ _ observed with ⟨⟨moved, emptySlot⟩, takeOk, observed⟩
        cases observed
        rfl
      · rcases record_rust_bind_success _ _ _ observed with ⟨⟨slot, putBack⟩, slotOk, observed⟩
        rcases record_rust_bind_success _ _ _ observed with ⟨⟨moved, emptySlot⟩, takeOk, observed⟩
        rcases record_rust_bind_success _ _ _ observed with ⟨valid, validOk, observed⟩
        rcases record_rust_bind_success _ _ _ observed with ⟨⟨targetSlot, putTarget⟩, targetSlotOk, observed⟩
        rcases record_rust_bind_success _ _ _ observed with ⟨slots, slotsOk, observed⟩
        cases observed
        rfl

/-- Future publication either retains the entry on a range or eviction refusal or installs its actual final receive chain, with or without the eviction of the oldest cached keys; its staged-slot backend need not satisfy a separate chain certificate. -/
theorem record_future_publication_initial_chain (entry : Kernel)
    (pending : PendingReceive ChainH Slot) (result : Kernel) (flag : Bool)
    (entryHeld : initialReceiveLineage entry = flag)
    (chainHeld : recordInitialChain pending.final_receive_chain = flag)
    (observed : publish_future_receive entry pending = .ok result) :
    initialReceiveLineage result = flag := by
  unfold publish_future_receive at observed
  rcases record_rust_bind_success _ _ _ observed with ⟨firstIndex, firstOk, observed⟩
  rcases record_rust_bind_success _ _ _ observed with ⟨skipped, skippedOk, observed⟩
  rcases record_rust_bind_success _ _ _ observed with ⟨capacity, capacityOk, observed⟩
  split at observed
  · cases observed
    exact entryHeld
  · rcases record_rust_bind_success _ _ _ observed with ⟨remaining, remainingOk, observed⟩
    split at observed
    · cases observed
      exact entryHeld
    · split at observed
      · rcases record_rust_bind_success _ _ _ observed with ⟨found, foundOk, observed⟩
        split at observed
        · cases observed
          exact entryHeld
        · split at observed
          · rcases record_rust_bind_success _ _ _ observed with ⟨compacted, compactedOk, observed⟩
            rcases record_rust_bind_success _ _ _ observed with ⟨⟨staged, slots⟩, stagedOk, observed⟩
            cases observed
            exact chainHeld
          · cases observed
            exact entryHeld
      · rcases record_rust_bind_success _ _ _ observed with ⟨⟨staged, slots⟩, stagedOk, observed⟩
        cases observed
        exact chainHeld

/-- The actual optional plaintext reply chooses rollback or original cached/future publication; no plaintext is used to classify publication. -/
theorem record_opening_finish_initial_chain {Context Plaintext : Type}
    (pending : RawCtxInterpretedOpening.Opening ChainH ChainH Slot Context)
    (reply : core.option.Option Plaintext) (flag : Bool)
    (held : RecordOpeningLineage pending flag)
    (result : Kernel × core.option.Option Plaintext)
    (observed : RawCtxInterpretedOpening.finish pending reply = .ok result) :
    initialReceiveLineage result.1 = flag := by
  cases reply with
  | none =>
    simp only [RawCtxInterpretedOpening.finish, Aeneas.Std.RustM.ok.injEq] at observed
    rw [← observed]
    exact held.1
  | some plaintext =>
    cases preparedEq : pending.prepared with
    | PreparedReceiveCachedCase cached =>
      simp only [RawCtxInterpretedOpening.finish, preparedEq] at observed
      rcases record_rust_bind_success _ _ _ observed with ⟨published, publishedOk, observed⟩
      simp only [Aeneas.Std.RustM.ok.injEq] at observed
      rw [← observed]
      exact (record_cached_publication_initial_chain pending.entry cached published publishedOk).trans held.1
    | PreparedReceiveFutureCase future =>
      simp only [RawCtxInterpretedOpening.finish, preparedEq] at observed
      rcases record_rust_bind_success _ _ _ observed with ⟨published, publishedOk, observed⟩
      simp only [Aeneas.Std.RustM.ok.injEq] at observed
      rw [← observed]
      have chainHeld := held.2
      rw [preparedEq] at chainHeld
      exact record_future_publication_initial_chain pending.entry future published flag held.1 chainHeld publishedOk

/-- The original total normal finish discharges its successful RustM observation internally; only the finite preparation invariant remains as an intermediate fact. -/
theorem record_normal_finish_initial_chain {Context Plaintext : Type}
    (pending : RawCtxInterpretedOpening.Opening ChainH ChainH Slot Context)
    (reply : core.option.Option Plaintext) (flag : Bool)
    (held : RecordOpeningLineage pending flag) :
    initialReceiveLineage (RawCtxChainReceive.normalFinish pending reply).1 = flag := by
  exact record_opening_finish_initial_chain pending reply flag held _
    (RawCtxChainReceive.normalFinish_exact pending reply)

/-- Actual finite preparation supplies the class condition internally, so either rejection or every subsequent original normal finish keeps the entering receive-chain class. -/
theorem record_prepared_finish_initial_chain {n : Nat} {source : RegistrationNativeMldsa.Source}
    {P KemSK Plaintext : Type} (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (entry : Kernel) (target : Std.U64)
    (context : RawCtxWholeOwner.OpenContext) (before : SlotViewType n source P KemSK)
    (reply : core.option.Option Plaintext) :
    let stage := (recordPreparedState (source := source) kdf world direction position
      (RawCtxChainReceive.normalBegin entry target context) before).1
    match stage with
    | .inl rejected => initialReceiveLineage rejected = initialReceiveLineage entry
    | .inr pending => initialReceiveLineage (RawCtxChainReceive.normalFinish pending reply).1 =
        initialReceiveLineage entry := by
  have held := record_prepared_entry_initial_chain kdf world direction position entry target context before
  dsimp only
  generalize stageEq : (recordPreparedState (source := source) kdf world direction position
    (RawCtxChainReceive.normalBegin entry target context) before).1 = stage at held ⊢
  cases stage with
  | inl rejected => exact held
  | inr pending => exact record_normal_finish_initial_chain pending reply _ held

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_cached_publication_initial_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_cached_publication_initial_chain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_future_publication_initial_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_future_publication_initial_chain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_finish_initial_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_finish_initial_chain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_initial_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_initial_chain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_finish_initial_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_finish_initial_chain


#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_cached_publication_initial_chain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_rust_bind_success]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_future_publication_initial_chain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_rust_bind_success]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_finish_initial_chain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_cached_publication_initial_chain,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_future_publication_initial_chain]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_initial_chain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_finish_initial_chain]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_finish_initial_chain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepared_entry_initial_chain,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_normal_finish_initial_chain]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
