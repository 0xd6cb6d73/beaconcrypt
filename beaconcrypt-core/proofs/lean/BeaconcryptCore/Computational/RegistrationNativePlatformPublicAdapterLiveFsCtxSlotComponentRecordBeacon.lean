-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordServer

/-! Physical Beacon storage retains every inactive lifecycle field and the actual established shell. Original owner calls supply all source and supported-state facts internally, with no caller phase, admission or freshness certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive RawCtxMaterialInterpretation
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}
variable {I Reader Response : Type} {base : OracleSpec I}

/-- Exact physical phase-shell storage, retaining every inactive phase and attempted receive. -/
abbrev RecordBeacon := RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State Kernel

/-- The existing BOTH-chain material projection changes only the established kernel in the complete physical storage. -/
def projectRecordBeacon (key : CtxKey) (before : RecordBeacon) :
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH :=
  (projectPhase key before.1, before.2)

/-- The actual physical Beacon handler uses the original phase/shell dispatch and closed owner calls with the fixed Envelope. -/
noncomputable def beaconRecords (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) : QueryImpl RawCtxMixedOwner.SourceSpec
      (StateT RecordBeacon (StateT Frames (ServiceM n source P KemSK))) :=
  RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler (ownerHandler reserve) decode

private theorem beacon_handler_run {K : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (operation : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.OwnerOperation K m)
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State K) :
    (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler operation decode query).run before =
      (match before.1 with
      | .inactive _ => match query with
          | .inl _ => pure (none, before)
          | .inr _ => pure (.None, (before.1, before.2 + 1))
      | .established shell kernel => do
          let result ← (operation shell.identityKeyId decode query).run
            ⟨kernel, shell.control.server_binding.identity_key_id,
              PqxdhRefinement.absBytes shell.associatedData, (), before.2⟩
          pure (result.1, (.established shell result.2.kernel, result.2.rawAttempts))) := rfl

/-- Every actual physical Beacon query restores its complete original native storage/reply/frame/Word marginal. All inactive, stored-AD, rollback and failed-send outcomes are internal cases, without a caller phase/source certificate. -/
theorem beacon_query_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (storage : RecordBeacon)
    (past : Frames) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (((result.1.1.1.1, projectRecordBeacon key result.1.1.1.2), result.1.1.2),
        projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((((beaconRecords reserve decode query).run storage).run past).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
          (RawCtxChainOwner.ownerImpl (nativeOwnerCalls setup codec reserve)) decode query).run
            (projectRecordBeacon key storage)).run past).run (projectState key ctx.2.cache before)) := by
  dsimp only
  rw [beaconRecords, beacon_handler_run, beacon_handler_run]
  cases phase : storage.1 with
  | inactive original =>
      cases query <;> simp only [projectRecordBeacon, projectPhase, phase,
        StateT.run_pure, simulateQ_pure, map_pure]
  | established shell kernel =>
      simp only [projectRecordBeacon, projectPhase, phase, bind_pure_comp,
        StateT.run_map, simulateQ_map, Functor.map_map]
      have law := owner_query_source setup codec reserve world stop direction ordinal shell.identityKeyId decode query
        ⟨kernel, shell.control.server_binding.identity_key_id,
          PqxdhRefinement.absBytes shell.associatedData, (), storage.2⟩ past before ctx held
      have wrapped := congrArg (fun work => (fun result =>
        (((result.1.1.1, ((.established shell result.1.1.2.kernel, result.1.1.2.rawAttempts) :
          RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State
            RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH)), result.1.2), result.2)) <$> work) law
      simpa only [Functor.map_map, projectRecordBeacon, projectPhase, projectKernel, mapRecordOwner] using wrapped

/-- SAME actual physical Beacon support supplies complete changing Word/CTX Prefix through all inactive and established outcomes. No caller body or poststate promise is used. -/
theorem beacon_query_prefix
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (storage : RecordBeacon)
    (past : Frames) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((RawCtxMixedOwner.SourceSpec.Range query × RecordBeacon) × Frames) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((beaconRecords reserve decode query).run storage).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [beaconRecords, beacon_handler_run] at supported
  cases phase : storage.1 with
  | inactive original =>
      cases query <;>
        simp only [phase, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
      all_goals subst result
      all_goals exact held
  | established shell kernel =>
      simp only [phase, bind_pure_comp, StateT.run_map, simulateQ_map, support_map] at supported
      obtain ⟨actual, reached, rfl⟩ := supported
      exact owner_query_prefix crypto key kdf world stop direction ordinal reserve shell.identityKeyId decode query
        ⟨kernel, shell.control.server_binding.identity_key_id,
          PqxdhRefinement.absBytes shell.associatedData, (), storage.2⟩ past before ctx held actual reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.RecordBeacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.RecordBeacon
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.projectRecordBeacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.projectRecordBeacon
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beaconRecords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beaconRecords
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_query_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_query_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.projectRecordBeacon includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectPhase]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beaconRecords includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ownerHandler]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_query_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beacon_query_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_query_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.beaconRecords excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]
