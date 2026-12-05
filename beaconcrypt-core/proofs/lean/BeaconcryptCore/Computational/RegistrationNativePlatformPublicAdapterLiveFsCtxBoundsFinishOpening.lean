-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsFinishPreparation

/-! The actual first-payload opening uses one compound material call, preserves parser and optional refusal outcomes, both independent returned chains, local markers and the complete reached Word. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- One literal compound payload call retains malformed-frame refusal and actual hash metadata at one hash/raw allowance. -/
theorem finish_payload_world_class (kind : QueryClass) (material : Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext) (before : RecordState n) :
    ((Component.InitialOpening.payloadWorld material prepared payload context).run before).IsQueryBoundP
      (servicePredicate kind) (openingCost kind) := by
  unfold Component.InitialOpening.payloadWorld Component.InitialOpening.payloadCall
  simp only [StateT.run]
  rw [← Nat.add_zero (openingCost kind)]
  exact isQueryBoundP_bind (material_open_service_class kind _) (fun _ _ => isQueryBoundP_pure _ _ _)

/-- Exact optional-Slice conversion and the original current-only post-hash mask retain the complete Word and actual query bill. -/
theorem finish_payload_word_class (kind : QueryClass) (material : Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext) (before : State n source P KemSK) :
    ((Component.InitialOpening.payloadMaskedWord material prepared payload context).run before).IsQueryBoundP
      (servicePredicate kind) (openingCost kind) := by
  unfold Component.InitialOpening.payloadMaskedWord
  apply finish_native_class_bound
  simpa only [Component.InitialOpening.payloadAbiWord, Component.InitialOpening.payloadWord,
    StateT.run_map, isQueryBoundP_map_iff] using
      world_work_class_bound kind _ (openingCost kind)
        (finish_payload_world_class kind material prepared payload context) before

/-- The original Future suffix consumes the same material once and retains all returned chains and actual local receipt updates. -/
theorem finish_payload_suffix_class (kind : QueryClass)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : Slot) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.InitialOpening.payloadSuffix ready send receive next material context).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) (openingCost kind) := by
  simpa only [Component.InitialOpening.payloadSuffix, StateT.run, isQueryBoundP_map_iff] using
    finish_payload_word_class kind material 1#u64 ready.applicationCiphertext context before.2

/-- Literal first-chain preparation feeds its actual material and next chain to the same opening suffix. -/
theorem finish_cell_opening_class (kind : QueryClass) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.InitialOpening.cellOpening kdf ready context).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) (openingCost kind) := by
  unfold Component.InitialOpening.cellOpening
  simp only [StateT.run]
  cases RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf (before.2.1.1.roots ready.reference) with
  | none => exact isQueryBoundP_pure _ _ _
  | some chains =>
    rcases chains with ⟨first, second⟩
    dsimp only
    rw [← Nat.zero_add (openingCost kind)]
    exact isQueryBoundP_bind (cells_service_bound kind (step first))
      (fun derived _ => finish_payload_suffix_class kind ready second first derived.1 derived.2 context owners environment before)

/-- The original pre-KDF metadata update changes only local Env before the actual cell/opening computation. -/
theorem finish_kdf_opening_class (kind : QueryClass) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.InitialOpening.kdfOpening kdf ready context).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) (openingCost kind) := by
  exact finish_cell_opening_class kind kdf ready context owners
    (Component.InitialOpening.markEnv environment [.ratchetKdf]) before

/-- The actual unfiltered first-record parser internally chooses its real context or original refusal, without caller validity/admission assumptions. -/
theorem finish_initial_opening_class (kind : QueryClass) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.InitialOpening.initialOpening kdf ready).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) (openingCost kind) := by
  unfold Component.InitialOpening.initialOpening
  simp only [StateT.run]
  cases record.OpenFrameContext.from_frame ready.applicationCiphertext ready.binding.associated_data
      ready.candidate.server_binding.identity_key_id with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok result => cases result with
    | none => exact isQueryBoundP_pure _ _ _
    | some context =>
      exact finish_kdf_opening_class kind kdf ready context owners
        (Component.InitialOpening.markEnv environment [.initialKdf]) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_payload_world_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_payload_world_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_payload_word_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_payload_word_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_payload_suffix_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_payload_suffix_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_cell_opening_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_cell_opening_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_kdf_opening_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_kdf_opening_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_initial_opening_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_initial_opening_class

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_payload_world_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.material_open_service_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_payload_word_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_work_class_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_native_class_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_payload_suffix_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_payload_word_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_initial_opening_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_kdf_opening_class]
