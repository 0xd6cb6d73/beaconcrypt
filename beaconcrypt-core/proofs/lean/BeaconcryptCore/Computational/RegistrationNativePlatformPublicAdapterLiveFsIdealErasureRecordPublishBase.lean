-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordOuterBase
/-! Narrow data and support facts prepare actual physical Beacon publication. Supported-result facts concern ONE actual computation, and list lookup laws preserve exact in-range/out-of-range behavior; final physical conditions remain to be discharged internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}

/-- A SAME-computation tag equation determines the tag at ONE actual supported result; no source inverse or independently supported second execution is used. -/
theorem record_tag_at_support {I A T : Type} {spec : OracleSpec I} (work : OracleComp spec A)
    (tag : A → T) (fixed : T)
    (held : (fun actual => (tag actual, actual)) <$> work =
      (fun actual => (fixed, actual)) <$> work)
    {actual : A} (observed : actual ∈ support work) : tag actual = fixed := by
  have tagged : (tag actual, actual) ∈ support (PFunctor.FreeM.map (fun value => (tag value, value)) work) := by
    rw [OracleComp.support_freeM_map]
    exact ⟨actual, observed, rfl⟩
  change (tag actual, actual) ∈ support ((fun value => (tag value, value)) <$> work) at tagged
  rw [held] at tagged
  obtain ⟨other, _, same⟩ := OracleComp.mem_support_map_peel (fun value => (fixed, value)) work tagged
  exact congrArg Prod.fst same

/-- The actual phase class used by physical owner-table lookup, independent of the raw-attempt counter. -/
def recordPhaseInitialClass (phase : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase Kernel) : Bool :=
  recordBeaconInitialClass (phase, 0)

/-- Every entering attempt counter gives the SAME exact phase class. -/
theorem record_phase_initial_class_attempts
    (phase : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase Kernel) (attempts : Nat) :
    recordBeaconInitialClass (phase, attempts) = recordPhaseInitialClass phase := by
  cases phase <;> rfl

/-- Literal list publication preserves every optional class lookup when its actual entering entry and returned class agree; no successful out-of-range update is assumed. -/
theorem record_phase_class_lookup_set
    (owners : List (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase Kernel))
    (owner index : Nat) (entered replacement : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase Kernel)
    (observed : owners[owner]? = some entered)
    (sameClass : recordPhaseInitialClass replacement = recordPhaseInitialClass entered) :
    recordPhaseInitialClass <$> (owners.set owner replacement)[index]? =
      recordPhaseInitialClass <$> owners[index]? := by
  by_cases sameIndex : owner = index
  · subst index
    rw [List.getElem?_set_self', observed]
    change some (recordPhaseInitialClass replacement) = some (recordPhaseInitialClass entered)
    exact congrArg some sameClass
  · rw [List.getElem?_set_ne sameIndex]

/-- Table and exact phase-class facts for ONE actual supported Beacon result are supplied internally by its SAME-computation joint law, for use inside physical publication. -/
theorem record_beacon_supported_publication_facts {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (beacon : Records.RecordBeacon)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    ∀ result ∈ support (erasedRecordBeaconQuery keep kdf world stop direction position reserve
      decode query beacon frames before),
      recordPhysicalOwners (source := source) result.2 = recordPhysicalOwners (source := source) before ∧
      recordBeaconInitialClass result.1.1.2 = recordBeaconInitialClass beacon := by
  intro result observed
  have same := record_tag_at_support
    (erasedRecordBeaconQuery keep kdf world stop direction position reserve decode query beacon frames before)
    (fun actual => (recordPhysicalOwners (source := source) actual.2, recordBeaconInitialClass actual.1.1.2))
    (recordPhysicalOwners (source := source) before, recordBeaconInitialClass beacon)
    (record_beacon_joint_physical_owners_initial_tag keep kdf world stop direction position reserve decode query beacon frames before)
    observed
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

/-- For ONE actual supported Beacon result, the literal returned-phase list update preserves EVERY optional class lookup. Its entering lookup is the local physical admission branch, not a final caller certificate. -/
theorem record_beacon_supported_publication_lookup {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (owner index : Nat) (entered : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase Kernel)
    (attempts : Nat) (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK)
    (selected : (recordPhysicalOwners (source := source) before)[owner]? = some entered) :
    ∀ result ∈ support (erasedRecordBeaconQuery keep kdf world stop direction position reserve
      decode query (entered, attempts) frames before),
      recordPhaseInitialClass <$> ((recordPhysicalOwners (source := source) result.2).set owner result.1.1.2.1)[index]? =
        recordPhaseInitialClass <$> (recordPhysicalOwners (source := source) before)[index]? := by
  intro result observed
  have held := record_beacon_supported_publication_facts keep kdf world stop direction position reserve
    decode query (entered, attempts) frames before result observed
  have returnedClass : recordPhaseInitialClass result.1.1.2.1 = recordPhaseInitialClass entered := by
    calc
      _ = recordBeaconInitialClass (result.1.1.2.1, result.1.1.2.2) :=
        (record_phase_initial_class_attempts result.1.1.2.1 result.1.1.2.2).symm
      _ = recordBeaconInitialClass (entered, attempts) := held.2
      _ = _ := record_phase_initial_class_attempts entered attempts
  rw [held.1]
  exact record_phase_class_lookup_set (recordPhysicalOwners (source := source) before)
    owner index entered result.1.1.2.1 selected returnedClass

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_at_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_at_support
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhaseInitialClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhaseInitialClass
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_phase_initial_class_attempts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_phase_initial_class_attempts
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_phase_class_lookup_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_phase_class_lookup_set
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_publication_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_publication_facts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_publication_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_publication_lookup

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_at_support includes [
  OracleComp.support_freeM_map,
  OracleComp.mem_support_map_peel]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPhaseInitialClass includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordBeaconInitialClass]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_phase_class_lookup_set includes [
  List.getElem?_set_self',
  List.getElem?_set_ne]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_publication_facts includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_tag_at_support,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_joint_physical_owners_initial_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_publication_lookup includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_beacon_supported_publication_facts,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_phase_class_lookup_set,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_phase_initial_class_attempts]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
