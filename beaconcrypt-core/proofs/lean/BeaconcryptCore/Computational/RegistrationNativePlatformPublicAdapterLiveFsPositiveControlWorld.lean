-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlFixture
/-! A concrete eager world keeps the protected root, directional ancestors and target key separate from zero-valued permitted disclosures. The target cell's successor is retained explicitly for the post-Test live-chain read. These local world facts do not assert that an initialized client has reached the event. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids PqxdhJointKdfGame
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt cellAt)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)

/-- A fixed byte word used only as explicit control data. -/
def controlWord (byte : UInt8) : RootOutput := List.Vector.replicate 32 byte

/-- The full source output keeps its actual message-key/nonce and successor slots together. -/
def controlCell (next : UInt8) : FullOutput :=
  materialChainEquiv.symm ((controlWord 1, List.Vector.replicate 12 0), controlWord next)

/-- Selected cells zero through two are eager; the next chain after cell two is zero, while every protected predecessor is one. -/
def controlWorld (direction : Direction) : CellService.World :=
  ⟨controlWord 1, fun _ => controlWord 1,
    fun other => if other = direction then [controlCell 1, controlCell 1, controlCell 0] else [controlCell 1]⟩

/-- Reordering the complete output recovers exactly both retained material slots and its actual next chain. -/
theorem controlCell_slots (next : UInt8) :
    (material (controlCell next), nextChain (controlCell next)) =
      ((controlWord 1, List.Vector.replicate 12 0), controlWord next) := by
  exact materialChainEquiv.apply_symm_apply _

/-- The next-chain slot is literal control data, so no injectivity premise is needed. -/
theorem controlCell_next (next : UInt8) : nextChain (controlCell next) = controlWord next := by
  exact congrArg Prod.snd (controlCell_slots next)

/-- The target key is the protected one-word, independently of its successor slot. -/
theorem controlCell_key (next : UInt8) : (material (controlCell next)).1 = controlWord 1 := by
  exact congrArg (fun result => result.1.1) (controlCell_slots next)

private theorem forall_direction (predicate : Direction → Prop) :
    (∀ direction, predicate direction) ↔ predicate .beaconToServer ∧ predicate .serverToBeacon :=
  ⟨fun proof => ⟨proof .beaconToServer, proof .serverToBeacon⟩,
    fun proof direction => match direction with
      | .beaconToServer => proof.1
      | .serverToBeacon => proof.2⟩

/-- The complete root, lineage and target-key exclusions accept these explicit local candidates in both directions. -/
theorem controlWorld_keyed (source : FixedHkdfSha512NoSaltSource) (direction : Direction) :
    CellService.eventK source (controlWorld direction) (fun _ : Unit => true)
      (fun other _ => RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.directionSpan direction 2 other)
      (fun _ => [controlWord 0, controlWord 0]) (fun _ => some (direction, 2)) () = true := by
  cases direction
  all_goals
    simp only [CellService.eventK, CellService.event,
      RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event,
      CellService.keyFree, CellService.keyAt, Bool.true_and, Bool.and_eq_true,
      Bool.not_eq_true_eq_eq_false, decide_eq_false_iff_not]
    simp [controlWorld, RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.directionSpan,
      cellAt, controlCell_key]
    simp [forall_direction, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one, chainAt, controlCell_next]
    decide

/-- The actual same-world live reveal at the post-target successor passes the prescribed stop and returns zero. -/
theorem controlWorld_later_read (source : FixedHkdfSha512NoSaltSource) (direction : Direction) :
    CellService.impl source (controlWorld direction) (stopFrom direction 2) (.reveal direction 3) =
      pure (.value (controlWord 0)) := by
  simp [CellService.impl, controlWorld, stopFrom, chainAt, controlCell_next]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlWord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlCell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlCell_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlCell_slots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlCell_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlCell_next

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlCell_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlCell_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlWorld_keyed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlWorld_keyed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlWorld_later_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlWorld_later_read
