-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInstall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotResolve

/-! Original reference installation retains known/legacy seed resolution, used markers and complete reached World state. The raw capability adds no administrative charge; its actual outer effect performs that original charge separately. Refusals keep the original no-query continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage (Server)

private theorem legacy_state_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

private def sourceServer (key : CtxKey) (existing : Server Kernel) :
    Server RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH :=
  ⟨existing.sender, RawCtxGenericRoleStorage.mapServer (projectKernel key) existing.records⟩

private def serverPost {n : Nat} (existing : Server Kernel) (keyId : U64) (binding : PeerBinding)
    (kernel : Kernel) (current : RecordState n) : RecordState n :=
  let peers := Function.update existing.records.server.peers keyId
    (some ⟨binding.identity, kernel, binding.associatedArray existing.records.server.identity⟩)
  { current with server := some { existing with records :=
    { existing.records with server := { existing.records.server with peers := peers } } } }

private def serverPostH {n : Nat}
    (existing : Server RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH)
    (keyId : U64) (binding : PeerBinding)
    (kernel : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH)
    (current : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n :=
  let peers := Function.update existing.records.server.peers keyId
    (some ⟨binding.identity, kernel, binding.associatedArray existing.records.server.identity⟩)
  { current with server := some { existing with records :=
    { existing.records with server := { existing.records.server with peers := peers } } } }

private theorem server_post_source {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache)
    (existing : Server Kernel) (keyId : U64) (binding : PeerBinding) (kernel : Kernel) (current : RecordState n) :
    projectRecord key cache (serverPost existing keyId binding kernel current) =
      serverPostH (sourceServer key existing) keyId binding (projectKernel key kernel) (projectRecord key cache current) := by
  simp [serverPost, serverPostH, sourceServer, projectRecord, RawCtxGenericRoleStorage.mapServer]
  funext kid
  by_cases same : kid = keyId <;> simp [same, RawCtxGenericRoleStorage.mapPeer]

/-- Actual reference installation preserves the original peer vacancy and unused-slot policy. -/
noncomputable def installServerRef {n : Nat} (keyId : U64) (binding : PeerBinding) (ref : KernelRef n) :
    StateT (RecordState n) (OracleComp ServiceSpec) Bool := fun before =>
  match before.server with
  | none => pure (false, before)
  | some existing =>
      if (existing.records.server.peers keyId).isNone && unused before .server ref then do
        let result ← (resolve .server ref).run before
        pure (true, serverPost existing keyId binding result.1 (markUsed result.2 .server ref))
      else pure (false, before)

private theorem server_ref_run {n : Nat} (keyId : U64) (binding : PeerBinding) (ref : KernelRef n)
    (before : RecordState n) :
    (installServerRef keyId binding ref).run before =
      match before.server with
      | none => pure (false, before)
      | some existing =>
          if (existing.records.server.peers keyId).isNone && unused before .server ref then
            (fun result => (true, serverPost existing keyId binding result.1 (markUsed result.2 .server ref))) <$>
              (resolve .server ref).run before
          else pure (false, before) := by
  simp only [installServerRef, StateT.run, bind_pure_comp]

private theorem source_server_ref_run {n : Nat} (keyId : U64) (binding : PeerBinding) (ref : KernelRef n)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installServerRefH keyId binding ref).run before =
      match before.server with
      | none => pure (false, before)
      | some existing =>
          if (existing.records.server.peers keyId).isNone &&
              RegistrationNativePlatformPublicAdapterLiveFsHandleWord.unusedH before .server ref then
            (fun result => (true, serverPostH existing keyId binding result.1
              (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.markUsedH result.2 .server ref))) <$>
                (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.resolveH .server ref).run before
          else pure (false, before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installServerRefH, StateT.run, bind_pure_comp]
  rfl

/-- The complete original reference-install result uses the same seed sampler and retains every CTX history/cache. -/
theorem install_server_ref_source {n : Nat}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (keyId : U64) (binding : PeerBinding) (ref : KernelRef n) (before : RecordState n)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectRecord key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((installServerRef keyId binding ref).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installServerRefH keyId binding ref).run
          (projectRecord key ctx.2.cache before)) := by
  have used := (unused_source key ctx.2.cache before .server ref).symm
  rw [server_ref_run, source_server_ref_run]
  cases found : before.server with
  | none =>
      have stored : (projectRecord key ctx.2.cache before).server = none := by simp only [projectRecord, found, Option.map_none]
      simp only [stored, simulateQ_pure, StateT.run_pure, map_pure]
  | some existing =>
      have stored : (projectRecord key ctx.2.cache before).server = some (sourceServer key existing) := by
        simp only [projectRecord, found, Option.map_some, sourceServer]
      simp only [stored, used]
      cases vacant : existing.records.server.peers keyId with
      | some peer =>
          have lookup : (sourceServer key existing).records.server.peers keyId =
              some (RawCtxGenericRoleStorage.mapPeer (projectKernel key) peer) := by
            simp only [sourceServer, RawCtxGenericRoleStorage.mapServer, vacant, Option.map_some]
          simp only [lookup, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
            simulateQ_pure, StateT.run_pure, map_pure]
      | none =>
          have lookup : (sourceServer key existing).records.server.peers keyId = none := by
            simp only [sourceServer, RawCtxGenericRoleStorage.mapServer, vacant, Option.map_none]
          simp only [lookup, Option.isNone_none, Bool.true_and]
          by_cases allowed : unused before .server ref = true
          · simp only [allowed, ite_true]
            have draws := resolve_source real decode ctxCrypto key crypto world stop direction ordinal .server ref before ctx
            have mapped := congrArg (fun work => (fun result =>
              ((true, serverPostH (sourceServer key existing) keyId binding result.1.1
                (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.markUsedH result.1.2 .server ref)), result.2)) <$> work) draws
            dsimp only [StateT.run] at mapped ⊢
            simpa only [simulateQ_map, legacy_state_map_apply, Functor.map_map,
              server_post_source, mark_used_source] using mapped
          · simp only [allowed, Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure, map_pure]

private def beaconPost {n : Nat} (owner : Nat) (shell : BeaconShell) (kernel : Kernel)
    (current : RecordState n) : RecordState n :=
  { current with owners := current.owners.set owner (.established shell kernel) }

private def beaconPostH {n : Nat} (owner : Nat) (shell : BeaconShell)
    (kernel : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH)
    (current : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n :=
  { current with owners := current.owners.set owner (.established shell kernel) }

private theorem beacon_post_source {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel) (current : RecordState n) :
    projectRecord key cache (beaconPost owner shell kernel current) =
      beaconPostH owner shell (projectKernel key kernel) (projectRecord key cache current) := by
  simp only [beaconPost, beaconPostH, projectRecord, List.map_set, projectPhase]

/-- Actual Beacon reference installation resolves only after the original readiness and unused-role guard. -/
noncomputable def installBeaconRef {n : Nat} (owner : Nat) (shell : BeaconShell) (ref : KernelRef n) :
    StateT (RecordState n) (OracleComp ServiceSpec) Bool := fun before =>
  if beaconReady before owner && unused before .beacon ref then do
    let result ← (resolve .beacon ref).run before
    pure (true, beaconPost owner shell result.1 (markUsed result.2 .beacon ref))
  else pure (false, before)

private theorem beacon_ref_run {n : Nat} (owner : Nat) (shell : BeaconShell) (ref : KernelRef n)
    (before : RecordState n) :
    (installBeaconRef owner shell ref).run before =
      if beaconReady before owner && unused before .beacon ref then
        (fun result => (true, beaconPost owner shell result.1 (markUsed result.2 .beacon ref))) <$>
          (resolve .beacon ref).run before
      else pure (false, before) := by
  simp only [installBeaconRef, StateT.run, bind_pure_comp]

private theorem source_beacon_ref_run {n : Nat} (owner : Nat) (shell : BeaconShell) (ref : KernelRef n)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installBeaconRefH owner shell ref).run before =
      if RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconReadyH before owner &&
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.unusedH before .beacon ref then
        (fun result => (true, beaconPostH owner shell result.1
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.markUsedH result.2 .beacon ref))) <$>
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.resolveH .beacon ref).run before
      else pure (false, before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installBeaconRefH, StateT.run, bind_pure_comp]
  rfl

/-- Every original Beacon guard/refusal and reached owner/seed/used/count/CTX result is retained together. -/
theorem install_beacon_ref_source {n : Nat}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owner : Nat) (shell : BeaconShell) (ref : KernelRef n) (before : RecordState n)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectRecord key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((installBeaconRef owner shell ref).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installBeaconRefH owner shell ref).run
          (projectRecord key ctx.2.cache before)) := by
  have ready := (beacon_ready_source key ctx.2.cache before owner).symm
  have used := (unused_source key ctx.2.cache before .beacon ref).symm
  rw [beacon_ref_run, source_beacon_ref_run]
  simp only [ready, used]
  by_cases allowed : (beaconReady before owner && unused before .beacon ref) = true
  · simp only [allowed, ite_true]
    have draws := resolve_source real decode ctxCrypto key crypto world stop direction ordinal .beacon ref before ctx
    have mapped := congrArg (fun work => (fun result =>
      ((true, beaconPostH owner shell result.1.1
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.markUsedH result.1.2 .beacon ref)), result.2)) <$> work) draws
    dsimp only [StateT.run] at mapped ⊢
    simpa only [simulateQ_map, legacy_state_map_apply, Functor.map_map,
      beacon_post_source, mark_used_source] using mapped
  · simp only [allowed, Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure, map_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installServerRef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installServerRef

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_server_ref_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_server_ref_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installBeaconRef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installBeaconRef

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_beacon_ref_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_beacon_ref_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installServerRef includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.resolve,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.markUsed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.unused]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installBeaconRef includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.resolve,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.markUsed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.beaconReady]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installServerRef excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectKernel]
