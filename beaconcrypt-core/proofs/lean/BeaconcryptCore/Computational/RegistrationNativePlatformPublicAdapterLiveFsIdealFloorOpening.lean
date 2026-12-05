-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver

/-! The actual first-opening payload updates primitive accounting while retaining the installed Server table. Original parsing, root/chain choice, local environment marks and all opening outcomes are retained. The concrete Beacon authentication dictionary supplies its actual hash/pure-verification floor internally, without a caller source, callback or frame certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters (RecordFloor native_floor)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

private theorem payload_world (material : RawCtxSelectedMessageKey.Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : RecordState n) (held : RecordFloor before) (result : Option Pqxdh.Bytes × RecordState n)
    (reached : result ∈ support ((Component.InitialOpening.payloadWorld material prepared payload context).run before)) :
    RecordFloor result.2 := by
  simp only [Component.InitialOpening.payloadWorld, StateT.run, mem_support_bind_iff] at reached
  obtain ⟨reply, _called, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  cases RawCtxFrameDecoding.fromPayload (TranscriptAuthParts.absSlice payload) <;> exact held

private theorem payload_word (material : RawCtxSelectedMessageKey.Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Option Pqxdh.Bytes × State n source P KemSK)
    (reached : result ∈ support ((Component.InitialOpening.payloadWord material prepared payload context).run before)) :
    ServerFloorH result.2.1.1 := by
  rw [Component.InitialOpening.payloadWord, world_work_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have actualFloor := payload_world material prepared payload context _ ((native_floor before.1.1).mp held) actual called
  exact (native_floor _).mpr actualFloor

private theorem finished_floor (work : ServiceM n source P KemSK A)
    (body : ∀ before, ServerFloorH before.1.1 →
      ∀ result ∈ support (work.run before), ServerFloorH result.2.1.1)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((Component.finishNative work).run before)) : ServerFloorH result.2.1.1 := by
  simp only [Component.finishNative, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact body before held actual called

/-- The actual ABI/masked first payload preserves the Server floor while retaining every original optional reply and poststate. -/
theorem payload_floor (material : RawCtxSelectedMessageKey.Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : core.option.Option (Slice U8) × State n source P KemSK)
    (reached : result ∈ support ((Component.InitialOpening.payloadMaskedWord material prepared payload context).run before)) :
    ServerFloorH result.2.1.1 := by
  apply finished_floor _ ?_ before held result reached
  intro state initial actual ran
  simp only [Component.InitialOpening.payloadAbiWord, StateT.run_map, support_map] at ran
  obtain ⟨opened, called, rfl⟩ := ran
  exact payload_word material prepared payload context state initial opened called

private theorem suffix_floor (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RawCtxSelectedMessageKey.Slot) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : ((RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
      pqxdh.BeaconAborted) × RegistrationNativeBeaconFrontend.State source) × Env) ×
        (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.InitialOpening.payloadSuffix ready send receive next material context).run owners).run environment).run before)) :
    ServerFloorH result.2.2.1.1 := by
  simp only [Component.InitialOpening.payloadSuffix, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact payload_floor material 1#u64 ready.applicationCiphertext context before.2 held actual called

private theorem cell_floor (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : ((RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
      pqxdh.BeaconAborted) × RegistrationNativeBeaconFrontend.State source) × Env) ×
        (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.InitialOpening.cellOpening kdf ready context).run owners).run environment).run before)) :
    ServerFloorH result.2.2.1.1 := by
  cases selected : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf (before.2.1.1.roots ready.reference) with
  | none =>
      simp only [Component.InitialOpening.cellOpening, StateT.run, selected, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | some chains =>
      simp only [Component.InitialOpening.cellOpening, StateT.run, selected, mem_support_bind_iff] at reached
      obtain ⟨derived, _called, continued⟩ := reached
      exact suffix_floor ready chains.2 chains.1 derived.1 derived.2 context owners environment before held result continued

/-- Actual initial opening retains original parse/root/chain branches and supplies payload preservation internally. -/
theorem initial_floor (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : ((RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
      pqxdh.BeaconAborted) × RegistrationNativeBeaconFrontend.State source) × Env) ×
        (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.InitialOpening.initialOpening kdf ready).run owners).run environment).run before)) :
    ServerFloorH result.2.2.1.1 := by
  cases parsed : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
    ready.candidate.server_binding.identity_key_id with
  | fail error =>
      simp only [Component.InitialOpening.initialOpening, StateT.run, parsed, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | div =>
      simp only [Component.InitialOpening.initialOpening, StateT.run, parsed, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | ok selected =>
      cases selected with
      | none =>
          simp only [Component.InitialOpening.initialOpening, StateT.run, parsed, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact held
      | some context =>
          simp only [Component.InitialOpening.initialOpening, StateT.run, parsed] at reached
          exact cell_floor kdf ready context owners
            (Component.InitialOpening.markEnv (Component.InitialOpening.markEnv environment [.initialKdf]) [.ratchetKdf])
            before held result reached

/-- The actual Beacon authentication dictionary preserves the floor with its same local and observation carrier. -/
theorem authentication_floor (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : ((RegistrationAuthenticationExecutor.Spec.Range query × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.authentication setup query).run owners).run environment).run before)) :
    ServerFloorH result.2.2.1.1 := by
  cases query with
  | hash request =>
      simp only [Component.BeaconFinish.authentication, StateT.run, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.public_hash
        (RegistrationInputs.hashBytes request) before.2 held actual called
  | mldsa request =>
      change result ∈ support (pure (((_, owners), environment), before) : OracleComp ServiceSpec _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | ed25519 request =>
      change result ∈ support (pure (((_, owners), environment), before) : OracleComp ServiceSpec _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening.payload_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening.payload_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening.payload_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.native_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening.initial_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening.initial_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening.initial_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening.payload_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening.authentication_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening.authentication_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorOpening.authentication_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.public_hash]
