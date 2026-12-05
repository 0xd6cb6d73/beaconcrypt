-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotBuildSource

/-! Actual first-chain preparation retains its supplied material constructor through every original Rust/control result. Completed-value source conditions are derived from that syntax and the selected coordinate, rather than caller whole-service promises or equality of key bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Pure original initialization retains the supplied local known/fresh material condition through every Rust and public-control branch. -/
theorem initial_pending_fresh (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (kernel : RustM Kernel) (material : Slot)
    (fresh : match material with | .known _ => True | .hidden nonce => nonce ∉ ctx.selected.1.usedNonces) :
    BuildSource.ScheduleFresh ctx (initialPending initial (kernel, material)) := by
  unfold initialPending
  simp only [Bind.bind, Aeneas.Std.bind]
  split
  · split
    · trivial
    · cases kernel with
      | ok value => exact fresh
      | fail error | div => trivial
  · trivial
  · trivial

/-- Away from the selected Server-to-Beacon zero cell, the actual first Server cell remains an ordinary constructor even when its bytes alias the target. -/
theorem initial_slot_known (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (direction : Direction) (ordinal : Nat) (away : direction ≠ .serverToBeacon ∨ ordinal ≠ 0) :
    ∃ material : ratchet.RatchetMaterial, slotAt crypto world direction ordinal .serverToBeacon 0 = .known material := by
  by_cases same : Direction.serverToBeacon = direction
  · subst direction
    have notzero : ordinal ≠ 0 := away.resolve_left (fun different => different rfl)
    simp [slotAt, RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slotAt, Ne.symm notzero]
  · simp [slotAt, same]

/-- Every actual supported birth outside the selected initial cell keeps an ordinary material constructor, with all absent and Rust-kernel outcomes retained. -/
theorem prepare_birth_known (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (away : direction ≠ .serverToBeacon ∨ ordinal ≠ 0) (beacon : Bool) (rootHandle : CellService.Handle)
    (result : Option (RustM Kernel × Slot))
    (supported : result ∈ support
      (simulateQ (implementation crypto world stop direction ordinal + CellService.coins)
        (prepareBirth crypto beacon rootHandle))) :
    match result with | none => True | some born => ∃ material : ratchet.RatchetMaterial, born.2 = .known material := by
  cases rootHandle with
  | known chain =>
      simp only [prepareBirth, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH, step,
        simulateQ_bind, simulateQ_spec_query, simulateQ_pure, QueryImpl.add_apply_inl, implementation] at supported
      subst result
      exact ⟨_, rfl⟩
  | root =>
      obtain ⟨material, matching⟩ := initial_slot_known crypto world direction ordinal away
      simp only [prepareBirth, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH, step,
        simulateQ_bind, simulateQ_spec_query, simulateQ_pure, QueryImpl.add_apply_inl, implementation] at supported
      subst result
      refine ⟨material, ?_⟩
      change slotAt crypto world direction ordinal .serverToBeacon 0 = .known material
      exact matching
  | lineage lineage index =>
      simp only [prepareBirth, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH,
        simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      trivial

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem schedule_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : InitialSpec.Domain) (before : State n source P KemSK) :
    (serverSchedule crypto request).run before =
      (fun born => ((match born with | none => .div | some value => initialPending request.2 value),
        recordKindState .ratchetKdf true (recordKindState .initialKdf false before))) <$>
      simulateQ cellQueries (prepareBirth crypto false (before.1.1.roots request.1)) := by
  simp only [serverSchedule, recordKind, referenceHandle, StateT.run, bind_apply, pure_bind, StateT.lift]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  apply bind_congr
  intro born
  cases born <;> rfl

/-- The actual completed schedule supplies its local material condition internally at every noninitial target, without a caller method certificate or byte-alias premise. -/
theorem schedule_fresh_away {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (away : direction ≠ .serverToBeacon ∨ ordinal ≠ 0)
    (request : InitialSpec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (InitialSpec.Range request × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((serverSchedule crypto request).run before))).run ctx)) :
    BuildSource.ScheduleFresh result.2.2 result.1.1 := by
  rw [schedule_run] at supported
  simp only [simulateQ_map, StateT.run_map] at supported
  rw [source_cells] at supported
  simp only [Functor.map_map, support_map] at supported
  obtain ⟨born, bornSupported, rfl⟩ := supported
  cases born with
  | none => trivial
  | some born =>
      have ordinary := prepare_birth_known crypto world stop direction ordinal away false
        (before.1.1.roots request.1) (some born) bornSupported
      rcases born with ⟨kernel, slot⟩
      obtain ⟨material, matching⟩ := ordinary
      dsimp only at matching
      subst slot
      exact initial_pending_fresh ctx.2 request.2 kernel (.known material) True.intro

section Native
open BeaconcryptCore.Refinement
variable {n : Nat} {source : RegistrationNativeMldsa.Source}
variable {P KemSK E I Reader Response : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]

/-- The actual complete REAL service restores its original native behavior in the noninitial coordinate case, deriving every local capability condition internally. -/
theorem service_source_away
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (away : direction ≠ .serverToBeacon ∨ ordinal ≠ 0)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (credential : RegistrationNativeMldsa.Credential source)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK)
    (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) (next, ctx) before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Known.source true decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((Build.service setup.source decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
            credential writer control reference initial).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildServiceH setup codec credential view failure allocation
            erased helper writer control reference initial).run (projectState key ctx.cache before)) := by
  dsimp only
  let key := CellService.keyAt setup.source world (direction, ordinal)
  let prefixRun := (simulateQ (Known.source true decode setup.source.crypto key)
    (simulateQ (evaluateCells setup.source world stop direction ordinal)
      ((serverSchedule setup.source (reference, initial)).run before))).run (next, ctx)
  let projectPrefix := fun (scheduled : (InitialSpec.Range (reference, initial) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) =>
    ((RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust (projectPending key) scheduled.1.1,
      projectState key scheduled.2.2.cache scheduled.1.2), scheduled.2)
  let continueSource := fun (scheduled :
      ((RustM (core.result.Result (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) pqxdh.ServerState) ×
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
        (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))) =>
    (fun result => (some result.1, result.2)) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((BuildSource.sourceAfterSchedule setup codec view failure allocation erased credential helper writer control
          scheduled.1.1).run scheduled.1.2)
  have scheduleLaw := server_schedule_source true decode setup.source.crypto setup.source world stop direction ordinal
    (reference, initial) before (next, ctx)
  dsimp only at scheduleLaw
  rw [BuildSource.service_run, BuildSource.source_service_run]
  simp only [simulateQ_bind, StateT.run_bind, map_bind]
  calc
    _ = (projectPrefix <$> prefixRun) >>= continueSource := by
      rw [bind_map_left]
      apply bind_congr_of_forall_mem_support
      intro scheduled supported
      exact BuildSource.after_schedule_source setup codec view converted failure length decode world stop direction ordinal
        allocation erased credential helper writer control key scheduled.1.1 scheduled.1.2 scheduled.2.1 scheduled.2.2
        (server_schedule_prefix true decode setup.source.crypto key setup.source world stop direction ordinal
          (reference, initial) before (next, ctx) held scheduled supported)
        (schedule_fresh_away true decode setup.source.crypto key setup.source world stop direction ordinal away
          (reference, initial) before (next, ctx) scheduled supported)
    _ = _ := by
      rw [scheduleLaw]
      simp only [bind_map_left, continueSource]

end Native

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.initial_pending_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.initial_pending_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.initial_slot_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.initial_slot_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.prepare_birth_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.prepare_birth_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.schedule_fresh_away' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.schedule_fresh_away

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.service_source_away' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.service_source_away

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.schedule_fresh_away includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.initial_pending_fresh,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.prepare_birth_known,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.source_cells]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.prepare_birth_known includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.initial_slot_known]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.service_source_away includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.server_schedule_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.server_schedule_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.schedule_fresh_away]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.service_source_away includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.after_schedule_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.source_service_run]
