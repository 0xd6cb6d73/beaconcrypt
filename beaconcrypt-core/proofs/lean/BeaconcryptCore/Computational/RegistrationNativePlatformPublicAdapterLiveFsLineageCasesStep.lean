-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop
import BeaconcryptCore.Computational.RawCtxChainReceiveBounds
/-! Actual direction-indexed derivation queries retain their eager position, opaque successor and complete primitive/platform/frame effects. These local source laws do not assume an initialized floor or a cache certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)

/-- The actual handle step asks exactly the same directional eager index and advances only its opaque successor. -/
theorem chain_step (direction : Direction) (index : Nat) :
    chainStep (direction, .lineage index) = (do
      let value ← (CellService.Spec + unifSpec).query (.inl (.step direction index))
      pure ((direction, .lineage (index + 1)), RawCtxFreshChainCut.concreteMaterial value)) := by
  rfl

/-- Every fixed World answers the actual opaque step from exactly that eager index, independently of the stop schedule. -/
theorem chain_step_run (source : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (index : Nat) :
    simulateQ (CellService.impl source world stop + CellService.coins) (chainStep (direction, .lineage index)) =
      pure ((direction, .lineage (index + 1)), RawCtxFreshChainCut.concreteMaterial
        (material (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt source
          (world.start direction) (world.cells direction) index))) := by
  rfl

/-- Actual record derivation preserves the platform/frame state and charges the reached primitive exactly once. -/
theorem derive_step_run {P : Type} (source : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (index : Nat)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × Frames) :
    simulateQ (CellService.impl source world stop + CellService.coins)
      (((deriveH (cellH (P := P))
        (direction, .lineage index)).run primitive).run before) =
      pure ((((direction, .lineage (index + 1)), RawCtxFreshChainCut.concreteMaterial
        (material (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt source
          (world.start direction) (world.cells direction) index))),
        RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive primitive), before) := by
  rfl

/-- The actual opaque-kernel controller permits at most 51 derivations and one opening, including rejected or repeated attempts. -/
theorem receive_bounds (kernel : KernelH) (target : U64) (context : RawCtxWholeOwner.OpenContext) :
    (RawCtxChainReceive.execute (Plaintext := RawCtxWholeOwner.Decrypted) kernel target context).IsQueryBoundP
      (fun request => request.isLeft = true) 51 ∧
    (RawCtxChainReceive.execute (Plaintext := RawCtxWholeOwner.Decrypted) kernel target context).IsQueryBoundP
      (fun request => request.isRight = true) 1 := by
  exact ⟨RawCtxChainReceiveBounds.receive_bound kernel target context,
    RawCtxChainReceiveBounds.program_open_bound _⟩

/-- A refused opening restores precisely the saved opaque kernel; the callback's external poststate is not reset. -/
theorem finish_none (pending : RawCtxInterpretedOpening.Opening ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext) :
    RawCtxChainReceive.normalFinish pending (core.option.Option.None : core.option.Option RawCtxWholeOwner.Decrypted) =
      (pending.entry, core.option.Option.None) := by
  exact RustM.ok.inj (RawCtxChainReceive.normalFinish_exact pending core.option.Option.None).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.chain_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.chain_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.chain_step_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.chain_step_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.derive_step_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.derive_step_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.receive_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.receive_bounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.finish_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.finish_none
