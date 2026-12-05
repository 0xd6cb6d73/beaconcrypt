-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureCellRun

/-! The original initial parser and exact initialKdf/ratchetKdf marker timing retain every Rust/refusal branch before the same actual cell controller. Complete random and approved class-stamped joint results require no parser-admission or source invariant from the caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhJointKdfGame
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Canonical initial opening keeps the original parser and exact marker sequence before its same cell/CTX suffix. -/
noncomputable def erasedInitialOpening {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec Kept)
      (((RustM (core.result.Result (pqxdh.BeaconEstablished × session.SessionBinding × Kernel × (Slice U8 ⊕ Nat))
        pqxdh.BeaconAborted) × List (OwnerViewType n source P)) × Env) ×
          (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK)) :=
  let marked := InitialOpening.markEnv environment [.initialKdf]
  match record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
    ready.candidate.server_binding.identity_key_id with
  | .fail error => pure (((.fail error, owners), marked), before)
  | .div => pure (((.div, owners), marked), before)
  | .ok .None => pure (((openingInstallView direction position
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.rejected
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready)), owners), marked), before)
  | .ok (.Some context) => erasedInitialCellOpening (source := source) keep kdf world direction position ready context owners
      (InitialOpening.markEnv marked [.ratchetKdf]) before

/-- The entire original initialOpening parser and marker/controller composition retain the SAME full compiled random-replay result on ALL branches. -/
theorem initial_opening_compiled_view {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (projectInitialLocals direction position) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((InitialOpening.initialOpening kdf ready).run owners).run environment).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedInitialOpening (source := source) keep kdf world direction position ready
        (projectedOwners direction position before.2.1.1 owners) environment
        (before.1, slotView direction position before.2))).run (next, (replay.1, receiveView keep replay.2)) := by
  cases parsed : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id with
  | fail error =>
    simp only [InitialOpening.initialOpening, erasedInitialOpening, StateT.run, parsed, simulateQ_pure]
    rfl
  | div =>
    simp only [InitialOpening.initialOpening, erasedInitialOpening, StateT.run, parsed, simulateQ_pure]
    rfl
  | ok result =>
    cases result with
    | none =>
      simp only [InitialOpening.initialOpening, erasedInitialOpening, StateT.run, parsed, simulateQ_pure]
      rfl
    | some context =>
      simpa only [InitialOpening.initialOpening, erasedInitialOpening, InitialOpening.kdfOpening, StateT.run, parsed] using
        initial_cell_compiled_view keep decode crypto kdf world stop direction position fits ready context owners
          (InitialOpening.markEnv (InitialOpening.markEnv environment [.initialKdf]) [.ratchetKdf]) before next replay

/-- The identical entire initialOpening retains the approved class stamp and BOTH counters without caller parser-admission or source certificates. -/
theorem initial_opening_compiled_stamped_view {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (projectInitialLocals direction position) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((InitialOpening.initialOpening kdf ready).run owners).run environment).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedInitialOpening (source := source) keep kdf world direction position ready
        (projectedOwners direction position before.2.1.1 owners) environment
        (before.1, slotView direction position before.2))).run
          (next, (replay.1, replay.2.1, receiveView keep replay.2.2)) := by
  cases parsed : record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id with
  | fail error =>
    simp only [InitialOpening.initialOpening, erasedInitialOpening, StateT.run, parsed, simulateQ_pure]
    rfl
  | div =>
    simp only [InitialOpening.initialOpening, erasedInitialOpening, StateT.run, parsed, simulateQ_pure]
    rfl
  | ok result =>
    cases result with
    | none =>
      simp only [InitialOpening.initialOpening, erasedInitialOpening, StateT.run, parsed, simulateQ_pure]
      rfl
    | some context =>
      simpa only [InitialOpening.initialOpening, erasedInitialOpening, InitialOpening.kdfOpening, StateT.run, parsed] using
        initial_cell_compiled_stamped_view keep stamp respects decode crypto kdf world stop direction position fits ready context owners
          (InitialOpening.markEnv (InitialOpening.markEnv environment [.initialKdf]) [.ratchetKdf]) before next replay

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialOpening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialOpening
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_opening_compiled_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_opening_compiled_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_opening_compiled_stamped_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_opening_compiled_stamped_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_opening_compiled_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_cell_compiled_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_opening_compiled_stamped_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_cell_compiled_stamped_view]
