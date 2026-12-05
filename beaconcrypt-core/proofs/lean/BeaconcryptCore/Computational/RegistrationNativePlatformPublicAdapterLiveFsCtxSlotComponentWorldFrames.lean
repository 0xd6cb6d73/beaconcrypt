-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentEffects

/-! Actual legacy seed resolution and non-hash World commits retain the complete initialized prefix, including every permanent receipt at its own cut. The counted seed sampler is the original callback; pure owner, seed-table and used-field commits are framed separately from actual primitive changes. All supported preservation is derived from the actual component computation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- A pure reached-World commit that preserves its primitive pair keeps all current and historical prefix facts. -/
theorem replace_primitive_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (record : RecordState n) (before : State n source P KemSK) (held : PrefixInv key ctx before)
    (primitive : record.primitive = before.1.1.server.world.world.primitive) :
    PrefixInv key ctx (replaceRecord record before) := by
  rcases held with ⟨domain, present, ⟨counts, markers⟩, untouched⟩
  refine ⟨?_, ?_, ⟨?_, ?_⟩, untouched⟩
  · simpa only [replaceRecord, primitive] using domain
  · simpa only [StateCaches, replaceRecord, primitive] using present
  · simpa only [RecordLocal, replaceRecord, primitive] using counts
  · simpa only [replaceRecord, primitive] using markers

/-- Actual hidden-reference resolution runs the original counted seed-table sampler once and commits its actual returned table over the reached full Word. -/
theorem resolve_hidden_word_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (role : Role) (slot : Fin n) (before : State n source P KemSK) :
    (worldWork (resolve role (.hidden slot))).run before =
      (fun result =>
        (fromKernel (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.knownKernel
          (PqxdhRecordLiftWorld.kernel role result.1.1)),
          replaceRecord { result.2.1.1.server.world.world with seeds := result.1.2 } result.2)) <$>
        (worldWork (sampled ((PqxdhRecordLiftLazyTable.impl slot).run before.1.1.server.world.world.seeds))).run before := by
  rw [world_work_run, world_work_run]
  simp only [resolve, StateT.run, bind_pure_comp, Functor.map_map]
  rfl

/-- Every actual known or legacy hidden resolution preserves the complete combined prefix without a caller seed, state, source or sampler certificate. -/
theorem resolve_word_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (role : Role) (ref : KernelRef n) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (Kernel × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((worldWork (resolve role ref)).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  cases ref with
  | known current =>
      simp only [world_work_run, resolve, StateT.run_pure, map_pure, simulateQ_pure,
        support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
  | hidden slot =>
      rw [resolve_hidden_word_run] at supported
      simp only [simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨raw, reached, rfl⟩ := supported
      exact replace_primitive_prefix key raw.2
        { raw.1.2.1.1.server.world.world with seeds := raw.1.1.2 } raw.1.2
        (sampled_word_prefix decode ctxCrypto key crypto world stop direction ordinal
          ((PqxdhRecordLiftLazyTable.impl slot).run before.1.1.server.world.world.seeds) before ctx held raw reached) rfl

private def server_ref_record {n : Nat}
    (existing : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Server Kernel)
    (keyId : U64) (binding : PeerBinding) (kernel : Kernel) (record : RecordState n) : RecordState n :=
  let peers := Function.update existing.records.server.peers keyId
    (some ⟨binding.identity, kernel, binding.associatedArray existing.records.server.identity⟩)
  { record with server := some { existing with records :=
    { existing.records with server := { existing.records.server with peers := peers } } } }

private def beacon_ref_record {n : Nat} (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (record : RecordState n) : RecordState n :=
  { record with owners := record.owners.set owner (.established shell kernel) }

private theorem install_server_word_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (keyId : U64) (binding : PeerBinding) (ref : KernelRef n) (before : State n source P KemSK) :
    (worldWork (installServerRef keyId binding ref)).run before =
      match before.1.1.server.world.world.server with
      | none => pure (false, before)
      | some existing =>
          if (existing.records.server.peers keyId).isNone && unused before.1.1.server.world.world .server ref then
            (fun result => (true, replaceRecord
              (server_ref_record existing keyId binding result.1
                (markUsed result.2.1.1.server.world.world .server ref)) result.2)) <$> (worldWork (resolve .server ref)).run before
          else pure (false, before) := by
  simp only [world_work_run]
  cases found : before.1.1.server.world.world.server with
  | none => simp only [installServerRef, StateT.run, found, map_pure]; rfl
  | some existing =>
      simp only [installServerRef, StateT.run, found]
      split
      · simp only [bind_pure_comp, Functor.map_map]
        rfl
      · simp only [map_pure]
        rfl

private theorem install_beacon_word_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (owner : Nat) (shell : BeaconShell) (ref : KernelRef n) (before : State n source P KemSK) :
    (worldWork (installBeaconRef owner shell ref)).run before =
      if beaconReady before.1.1.server.world.world owner && unused before.1.1.server.world.world .beacon ref then
        (fun result => (true, replaceRecord
          (beacon_ref_record owner shell result.1
            (markUsed result.2.1.1.server.world.world .beacon ref)) result.2)) <$>
              (worldWork (resolve .beacon ref)).run before
      else pure (false, before) := by
  simp only [world_work_run]
  simp only [installBeaconRef, StateT.run]
  split
  · simp only [bind_pure_comp, Functor.map_map]
    rfl
  · simp only [map_pure]
    rfl


section Capabilities
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
variable (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
variable (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
variable (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

private theorem server_ref_prefix
    (keyId : U64) (binding : PeerBinding) (ref : KernelRef n) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (Bool × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((worldWork (installServerRef keyId binding ref)).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [install_server_word_run] at supported
  cases found : before.1.1.server.world.world.server with
  | none =>
      simp only [found, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
  | some existing =>
      simp only [found] at supported
      split at supported
      · simp only [simulateQ_map, StateT.run_map, support_map] at supported
        obtain ⟨raw, reached, rfl⟩ := supported
        refine replace_primitive_prefix key raw.2
          (server_ref_record existing keyId binding raw.1.1
            (markUsed raw.1.2.1.1.server.world.world .server ref)) raw.1.2
          (resolve_word_prefix decode ctxCrypto key crypto world stop direction ordinal
            .server ref before ctx held raw reached) ?_
        cases ref <;> rfl
      · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact held

private theorem beacon_ref_prefix
    (owner : Nat) (shell : BeaconShell) (ref : KernelRef n) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (Bool × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((worldWork (installBeaconRef owner shell ref)).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [install_beacon_word_run] at supported
  split at supported
  · simp only [simulateQ_map, StateT.run_map, support_map] at supported
    obtain ⟨raw, reached, rfl⟩ := supported
    refine replace_primitive_prefix key raw.2
      (beacon_ref_record owner shell raw.1.1
        (markUsed raw.1.2.1.1.server.world.world .beacon ref)) raw.1.2
      (resolve_word_prefix decode ctxCrypto key crypto world stop direction ordinal
        .beacon ref before ctx held raw reached) ?_
    cases ref <;> rfl
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held

/-- Every actual raw capability preserves the full combined prefix, deriving hash growth, seed sampling and owner/install frames internally. -/
theorem capability_word_prefix
    (query : (CapabilitySpec n).Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : ((CapabilitySpec n).Range query × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((worldWork (capability query)).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  cases query with
  | peerPresent keyId | ownerPresent owner =>
      rw [world_work_run] at supported
      simp only [capability, StateT.run, map_pure, simulateQ_pure] at supported
      subst result
      exact held
  | appendOwner identifier binding phase =>
      rw [world_work_run] at supported
      simp only [capability, StateT.run, map_pure, simulateQ_pure] at supported
      subst result
      exact replace_primitive_prefix key ctx _ before held rfl
  | advanceOwner owner phase =>
      rw [world_work_run] at supported
      simp only [capability, StateT.run] at supported
      cases found : before.1.1.server.world.world.owners[owner]? with
      | none =>
          simp only [found, map_pure, simulateQ_pure] at supported
          subst result
          exact held
      | some current => cases current with
        | inactive previous =>
            simp only [found] at supported
            split at supported
            all_goals
              simp only [map_pure, simulateQ_pure] at supported
              subst result
              exact replace_primitive_prefix key ctx _ before held rfl
        | established shell kernel =>
            simp only [found, map_pure, simulateQ_pure] at supported
            subst result
            exact held
  | installServer keyId binding ref =>
      exact server_ref_prefix decode ctxCrypto key crypto world stop direction ordinal keyId binding ref before ctx held result supported
  | installBeacon owner shell ref =>
      exact beacon_ref_prefix decode ctxCrypto key crypto world stop direction ordinal owner shell ref before ctx held result supported
  | hash bytes =>
      exact hash_word_prefix decode ctxCrypto key crypto world stop direction ordinal bytes before ctx held result supported


private theorem effect_word_run (query : (EnvEffects n).Domain) (before : State n source P KemSK) :
    (worldWork (effects query)).run before =
      let charged := replaceRecord (chargeKind (effectKind query) before.1.1.server.world.world) before
      match query with
      | .inl coin => (worldWork (sampled (unifSpec.query coin : ProbComp _))).run charged
      | .inr request => (worldWork (capability request)).run charged := by
  cases query <;> dsimp only <;> rw [world_work_run, world_work_run] <;> rfl

/-- The original precharge and actual callback together preserve the complete reached prefix for every World effect, including refusal and hash growth. -/
theorem effects_word_prefix
    (query : (EnvEffects n).Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : ((EnvEffects n).Range query × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((worldWork (effects query)).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [effect_word_run] at supported
  cases query with
  | inl coin =>
      exact sampled_word_prefix decode ctxCrypto key crypto world stop direction ordinal
        (unifSpec.query coin : ProbComp _) _ ctx
        (charge_state_prefix (effectKind (n := n) (.inl coin)) key before ctx held) result supported
  | inr request =>
      exact capability_word_prefix decode ctxCrypto key crypto world stop direction ordinal
        request _ ctx (charge_state_prefix (effectKind (n := n) (.inr request)) key before ctx held) result supported

end Capabilities

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.replace_primitive_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.replace_primitive_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.resolve_hidden_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.resolve_hidden_word_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.resolve_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.resolve_word_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_word_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_word_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.resolve_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.resolve_hidden_word_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.replace_primitive_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.resolve_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.replace_primitive_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.charge_state_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.replace_primitive_prefix excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_word_prefix excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.nonseal_program_eq]
