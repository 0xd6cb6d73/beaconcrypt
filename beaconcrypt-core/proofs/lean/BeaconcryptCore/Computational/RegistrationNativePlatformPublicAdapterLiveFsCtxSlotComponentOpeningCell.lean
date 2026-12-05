-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentOpeningObserved
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconOpeningCellRun

/-! The actual first-opening cell preparation keeps the original root-reference lookup, BOTH directional chains and one first-chain step. Its opaque material goes directly to the literal compound payload suffix over the same reached local and Word states. Incoming local parser/prefix fields are internal controller interfaces, not final source or whole-method premises. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

private theorem cell_bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

/-- Literal reference lookup and one actual first-chain step feed the original Future suffix with opaque material and both independent chain handles. -/
noncomputable def cellOpening {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (context : record.OpenFrameContext) : BeaconM n source P KemSK (RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted)) :=
  fun owners environment before =>
    match RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf (before.2.1.1.roots ready.reference) with
    | none => pure (((.div, owners), environment), before)
    | some (first, second) => do
      let derived ← simulateQ cellQueries (step first)
      ((((payloadSuffix ready second first derived.1 derived.2 context).run owners).run environment).run before)

/-- Component interpretation evaluates the same closed first-chain program and carries its full result into the suffix without changing any state in between. -/
theorem cell_opening_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((cellOpening kdf ready context).run owners).run environment).run before))).run ctx =
      (match RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf
        (before.2.1.1.roots ready.reference) with
      | none => pure ((((.div, owners), environment), before), ctx)
      | some (first, second) => do
          let derived ← simulateQ (implementation kdf world stop direction ordinal + CellService.coins) (step first)
          (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
            (simulateQ (evaluateCells kdf world stop direction ordinal)
              ((((payloadSuffix ready second first derived.1 derived.2 context).run owners).run environment).run before))).run ctx) := by
  simp only [cellOpening, StateT.run]
  cases found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf
    (before.2.1.1.roots ready.reference) with
  | none => rfl
  | some pair =>
      rcases pair with ⟨first, second⟩
      simp only [simulateQ_bind, cell_bind_apply]
      have cells := Component.source_cells RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
        crypto key kdf world stop direction ordinal (step first) ctx
      dsimp only [StateT.run] at cells
      rw [cells]
      simp only [bind_map_left]

/-- Actual supported cell preparation derives the suffix prefix and complete detached marker locality, including the original missing-chain refusal. -/
theorem cell_opening_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id = .ok (.Some context))
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted) ×
        RegistrationNativeBeaconFrontend.State source) × Env) ×
        (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((cellOpening kdf ready context).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  rw [cell_opening_run] at supported
  cases found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf
    (before.2.1.1.roots ready.reference) with
  | none =>
      simp only [found, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨held, localMarkers⟩
  | some pair =>
      rcases pair with ⟨first, second⟩
      simp only [found] at supported
      obtain ⟨derived, _stepped, reached⟩ := OracleComp.mem_support_bind_peel _ _ supported
      exact payload_suffix_prefix key ready second first derived.1 derived.2 context admitted crypto kdf world stop
        direction ordinal owners environment before ctx held localMarkers result reached

/-- The actual cell controller restores every original native result and complete reached Word; the full combined prefix is retained separately by its actual support law. -/
theorem cell_opening_source {n : Nat} {source : RegistrationNativeMldsa.Source} {I P KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id = .ok (.Some context))
    (agreement : agreement.BeaconAgreement) (dummySend dummyReceive dummyNext : ratchet.RatchetChain)
    (dummyMaterial : ratchet.RatchetMaterial) (dummyTranscript : commitment.CommitmentTranscript)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before.2)
    (localMarkers : Cache.SourceLocal (CellService.keyAt setup.source world (direction, ordinal))
      before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (((RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome
        (mapCompleted (projectKernel key)) result.1.1.1.1, result.1.1.1.2),
      projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((((cellOpening setup.source ready context).run owners).run environment).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingCellH setup wire ready
          (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.native id id agreement
            (PqxdhServerAuthBeaconFirstOpening.opening dummySend dummyReceive dummyNext dummyMaterial context)
            dummyTranscript)).run owners).run (projectEnv key ctx.2.cache environment)).run
              (before.1, projectState key ctx.2.cache before.2)) := by
  dsimp only
  rw [cell_opening_run,
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_cell_run]
  have roots : (projectState (CellService.keyAt setup.source world (direction, ordinal)) ctx.2.cache before.2).1.1.roots =
      before.2.1.1.roots := rfl
  rw [roots]
  cases found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH setup.source
    (before.2.1.1.roots ready.reference) with
  | none => simp only [simulateQ_pure, map_pure]; rfl
  | some pair =>
      rcases pair with ⟨first, second⟩
      simp only [simulateQ_bind, map_bind]
      rw [← step_exact setup.source world stop direction ordinal first]
      simp only [bind_map_left]
      apply bind_congr
      intro derived
      have complete := payload_suffix_source setup wire (CellService.keyAt setup.source world (direction, ordinal))
        world stop direction ordinal ready second first derived.1 derived.2 context admitted owners environment before
          ctx.1 ctx.2 held localMarkers
      obtain ⟨transcript, built, _address⟩ := first_transcript_source
        (CellService.keyAt setup.source world (direction, ordinal)) second first derived.1 derived.2
          ready.applicationCiphertext context
      simp only [Prod.map_def, id_eq, built]
      dsimp only at complete
      rw [built] at complete
      simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.continueOpenH] at complete
      have marginal := congrArg (fun work => Prod.fst <$> work) complete
      simpa only [Functor.map_map, id_map',
        RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.commitment] using marginal

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cellOpening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cellOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cell_opening_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cell_opening_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cell_opening_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cell_opening_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cell_opening_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cell_opening_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cellOpening includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadSuffix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cellOpening excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cell_opening_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_cells]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cell_opening_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_suffix_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cell_opening_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.opening_cell_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_suffix_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cell_opening_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_transcript_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.cell_opening_prefix includes [
  OracleComp.mem_support_bind_peel]
