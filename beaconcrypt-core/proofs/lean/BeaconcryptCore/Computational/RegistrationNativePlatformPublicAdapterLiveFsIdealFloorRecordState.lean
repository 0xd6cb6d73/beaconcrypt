-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects

/-! The complete ordinary send/receive, mixed owner and physical Beacon drivers preserve the actual installed Server floor through every adaptive typed continuation. A private finite-program induction composes the concrete callback proofs; exported concrete laws take no caller callback, source, frame or rank certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E A Metadata : Type}

private theorem program_holds {J I S B : Type} {spec : OracleSpec J} {base : OracleSpec I}
    (implementation : QueryImpl spec (StateT S (OracleComp base))) (holds : S → Prop)
    (step : ∀ query before, holds before → ∀ result ∈ support ((implementation query).run before), holds result.2)
    (work : OracleComp spec B) (before : S) (initial : holds before) (result : B × S)
    (reached : result ∈ support ((simulateQ implementation work).run before)) : holds result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure answer =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact initial
  | query_bind query suffix ih =>
      rw [OracleComp.run_simulateQ_query_bind] at reached
      rw [mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact ih middle.1 middle.2 (step query before initial middle called) result continued

private theorem nested_holds {J B : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT Frames (ServiceM n source P KemSK)))
    (step : ∀ query past before, ServerFloorH before.1.1 →
      ∀ result ∈ support (((implementation query).run past).run before), ServerFloorH result.2.1.1)
    (work : OracleComp spec B) (past : Frames) (before : State n source P KemSK)
    (initial : ServerFloorH before.1.1) (result : (B × Frames) × State n source P KemSK)
    (reached : result ∈ support (((simulateQ implementation work).run past).run before)) :
    ServerFloorH result.2.1.1 := by
  have flatStep : ∀ query current, ServerFloorH current.2.1.1 →
      ∀ actual ∈ support ((implementation.flattenStateT query).run current), ServerFloorH actual.2.2.1.1 := by
    intro query current held actual supported
    change actual ∈ support ((fun original => (original.1.1, (original.1.2, original.2))) <$>
      ((implementation query).run current.1).run current.2) at supported
    rw [support_map] at supported
    obtain ⟨original, called, rfl⟩ := supported
    exact step query current.1 current.2 held original called
  apply program_holds implementation.flattenStateT (fun current => ServerFloorH current.2.1.1)
    flatStep work (past, before) initial (result.1.1, (result.1.2, result.2))
  rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
  exact ⟨result, reached, rfl⟩

private theorem frame_derive (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (past : Frames) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × RawCtxSelectedMessageKey.Slot) × Frames) × State n source P KemSK)
    (reached : result ∈ support (((frameDerive chain).run past).run before)) : ServerFloorH result.2.1.1 := by
  simp only [frameDerive, StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.derive_floor chain before held actual called

/-- The actual complete adaptive receive driver supplies every reached native-floor input internally. -/
theorem receive_floor (kernel : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : ((Kernel × core.option.Option RawCtxWholeOwner.Decrypted) × Frames) × State n source P KemSK)
    (reached : result ∈ support (((receive kernel target context).run past).run before)) : ServerFloorH result.2.1.1 := by
  apply nested_holds receiveLabels ?_ (RawCtxChainReceive.execute kernel target context) past before held result reached
  intro query prior current initial actual called
  cases query with
  | inl chain => exact frame_derive chain prior current initial actual called
  | inr pending => exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.receive_open pending prior current initial actual called

/-- The actual complete send driver retains the native Server floor through every typed derive/seal/writer outcome. -/
theorem send_floor (decode : RawDecoder) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) (past : Frames) (before : State n source P KemSK)
    (held : ServerFloorH before.1.1)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (reached : result ∈ support (((send decode reserve kernel context).run past).run before)) : ServerFloorH result.2.1.1 := by
  apply nested_holds (sendLabels decode reserve) ?_ (RawCtxChainSend.execute kernel context) past before held result reached
  intro query prior current initial actual called
  cases query with
  | inl chain => exact frame_derive chain prior current initial actual called
  | inr pending => exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.send_seal decode reserve pending prior current initial actual called

private theorem send_owner_run {K M : Type} {m : Type → Type} [Monad m]
    (calls : RawCtxChainOwner.Calls K m) (sender : Std.U64) (plaintext : Pqxdh.Bytes)
    (original : RawCtxChainOwner.State K M) :
    (RawCtxChainOwner.sendOwner calls sender plaintext).run original =
      (if plaintext.isEmpty then pure (none, original) else do
        let result ← calls.send original.kernel ⟨plaintext, original.expectedSender, sender, original.associatedData⟩
        pure (result.2, {original with kernel := result.1})) := rfl

private theorem raw_owner_run {K M : Type} {m : Type → Type} [Monad m]
    (calls : RawCtxChainOwner.Calls K m) (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes)
    (original : RawCtxChainOwner.State K M) :
    (RawCtxChainOwner.rawReceive calls decode raw).run original =
      (if raw.isEmpty then pure (RawCtxChainOwner.publish original (original.kernel, .None)) else
      match decode raw with
      | none => pure (RawCtxChainOwner.publish original (original.kernel, .None))
      | some frame => if RawCtxReceive.ValidFrame original.expectedSender original.associatedData frame then do
          let result ← calls.receive original.kernel frame.sequence ⟨raw, frame, original.associatedData⟩
          pure (RawCtxChainOwner.publish original result)
        else pure (RawCtxChainOwner.publish original (original.kernel, .None))) := rfl

/-- The actual mixed owner controller supplies every reached native Server floor through all rejection and callback branches. -/
theorem owner_floor (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (original : RecordOwner Metadata) (past : Frames) (before : State n source P KemSK)
    (held : ServerFloorH before.1.1)
    (result : ((RawCtxMixedOwner.SourceSpec.Range query × RecordOwner Metadata) × Frames) × State n source P KemSK)
    (reached : result ∈ support ((((ownerHandler reserve sender decode query).run original).run past).run before)) :
    ServerFloorH result.2.1.1 := by
  cases query with
  | inl plaintext =>
      change result ∈ support ((((RawCtxChainOwner.sendOwner (ownerCalls reserve) sender plaintext).run original).run past).run before) at reached
      rw [send_owner_run] at reached
      by_cases empty : plaintext.isEmpty = true
      · simp only [empty,
          ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
        subst result
        exact held
      · simp only [empty,
          Bool.false_eq_true, ite_false, ownerCalls, bind_pure_comp, StateT.run_map, support_map] at reached
        obtain ⟨actual, called, rfl⟩ := reached
        exact send_floor RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve original.kernel _ past before held actual called
  | inr raw =>
      change result ∈ support ((((RawCtxChainOwner.rawReceive (ownerCalls reserve) decode raw).run original).run past).run before) at reached
      rw [raw_owner_run] at reached
      by_cases empty : raw.isEmpty = true
      · simp only [empty,
          ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
        subst result
        exact held
      · cases decoded : decode raw with
        | none =>
            simp only [empty,
              Bool.false_eq_true, ite_false, decoded, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
            subst result
            exact held
        | some frame =>
            by_cases valid : RawCtxReceive.ValidFrame original.expectedSender original.associatedData frame
            · simp only [empty,
                Bool.false_eq_true, ite_false, decoded, valid, ite_true, ownerCalls, bind_pure_comp,
                StateT.run_map, support_map] at reached
              obtain ⟨actual, called, rfl⟩ := reached
              exact receive_floor original.kernel frame.sequence _ past before held actual called
            · simp only [empty,
                Bool.false_eq_true, ite_false, decoded, valid, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
              subst result
              exact held

/-- The actual physical Beacon controller preserves the native Server floor in inactive and established phases. -/
theorem beacon_floor (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (original : RecordBeacon)
    (past : Frames) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : ((RawCtxMixedOwner.SourceSpec.Range query × RecordBeacon) × Frames) × State n source P KemSK)
    (reached : result ∈ support ((((beaconRecords reserve decode query).run original).run past).run before)) :
    ServerFloorH result.2.1.1 := by
  dsimp only [beaconRecords, RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, StateT.run] at reached
  cases phase : original.1 with
  | inactive status =>
      simp only [phase] at reached
      cases query with
      | inl plaintext =>
          change result ∈ support (pure (((none, original), past), before) : OracleComp ServiceSpec _) at reached
          simp only [support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact held
      | inr raw =>
          change result ∈ support (pure (((.None, (.inactive status, original.2 + 1)), past), before) : OracleComp ServiceSpec _) at reached
          simp only [support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact held
  | established shell kernel =>
      simp only [phase, bind_pure_comp] at reached
      change result ∈ support ((((fun actual : RawCtxMixedOwner.SourceSpec.Range query × RecordOwner Unit =>
        (actual.1, (.established shell actual.2.kernel, actual.2.rawAttempts))) <$>
        (ownerHandler reserve shell.identityKeyId decode query).run
          (_ : RawCtxChainOwner.State Kernel Unit)).run past).run before) at reached
      simp only [StateT.run_map, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact owner_floor reserve shell.identityKeyId decode query _ past before held actual called

private theorem beacon_step_run (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) :
    (beaconRecordStep reserve decode owner query).run before =
      (match before.1.1.server.world.world.owners[owner]? with
      | none => pure (PqxdhDeploymentNative.absent query, before)
      | some phase =>
          (fun result => (result.1.1.1, publishBeaconRecord owner result.1.1.2 result.1.2 result.2)) <$>
            (((beaconRecords reserve decode query).run
              (phase, before.1.1.server.world.world.ownerRaw owner)).run []).run before) := rfl

/-- The complete actual physical Beacon record step supplies its reached native Server floor internally before publication. -/
theorem beacon_step (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RawCtxMixedOwner.SourceSpec.Range query × State n source P KemSK)
    (reached : result ∈ support ((beaconRecordStep reserve decode owner query).run before)) :
    ServerFloorH result.2.1.1 := by
  rw [beacon_step_run] at reached
  cases selected : before.1.1.server.world.world.owners[owner]? with
  | none =>
      simp only [selected, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | some phase =>
      simp only [selected, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.publish_beacon owner actual.1.1.2
        actual.1.2 actual.2 (beacon_floor reserve decode query _ [] before held actual called)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.receive_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.receive_floor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.send_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.send_floor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.owner_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.owner_floor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.beacon_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.beacon_floor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.beacon_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.beacon_step

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.receive_floor includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.derive_floor, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.receive_open]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.send_floor includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.send_seal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.owner_floor includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.receive_floor, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.send_floor]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.beacon_floor includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.owner_floor]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.beacon_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecordState.beacon_floor, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.publish_beacon]
