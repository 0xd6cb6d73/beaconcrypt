-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
/-! Every successful actual current-chain or skipped-key read has the source root, direction and logical position of its own recorded registration birth. The handle interpretation preserves bytes and permits aliases; no entropy or distinct-key premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosure (kernel RecordOwner Secret)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Origin Birth sendInput receiveInput)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded (RecordedObjects)
open RawCtxSourceChainHandles RawCtxChainInitialization
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {KemSK R : Type} {mlSource : RegistrationNativeMldsa.Source}
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R
local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State

def isBeacon : Birth → Bool
  | .server _ _ => false
  | .beacon _ _ => true

omit material platform ed in
private theorem birth_origins (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (birth : Birth) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins source birth =
      (chainOf source id (initialSend (isBeacon birth) (.root birth.root)),
        chainOf source id (initialReceive (isBeacon birth) (.root birth.root))) := by
  cases birth <;> rfl

/-- A successful literal send-chain read supplies the actual recorded root and the current source send-counter handle. -/
theorem send (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : AdapterPublicWrapperState.MaterialView mlSource KemSK) (views : AdapterPublicWrapperStorage.Views)
    (shadow : Shadow) (objects : Objects) (invariant : RecordedObjects source views shadow objects)
    (owner : RecordOwner) (value : RatchetChain)
    (returned : RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views (.sendChain owner) objects = some (.chain value)) :
    ∃ origin current, shadow.roots owner = some origin ∧ kernel views owner objects = some current ∧
      value = chainOf source id (sendInput (isBeacon origin.birth) origin current.refined.control.send_sequence.val) := by
  cases selected : kernel views owner objects with
  | none => simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.read, selected, Option.map_none, reduceCtorEq] at returned
  | some current =>
    have valueEq : current.refined.send_chain = value := by
      simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosure.read, selected, Option.map_some, Option.some.injEq, Secret.chain.injEq] using returned
    obtain ⟨origin, recorded, positioned⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.lookup
      source views shadow objects invariant owner current selected
    have concrete := (RawCtxPositionedOwner.positioned_chains source.crypto _ _ current positioned).1
    have originsEq := congrArg Prod.fst (birth_origins source origin.birth)
    have handle := RawCtxSourceLineagePositions.chain_position source id
      (initialSend (isBeacon origin.birth) (.root origin.birth.root)) current.refined.control.send_sequence.val
    dsimp only at originsEq
    rw [← originsEq] at handle
    exact ⟨origin, current, recorded, rfl, valueEq.symm.trans (concrete.trans handle.symm)⟩

/-- A successful literal receive-chain read supplies the actual recorded root and the current source receive-counter handle. -/
theorem receive (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : AdapterPublicWrapperState.MaterialView mlSource KemSK) (views : AdapterPublicWrapperStorage.Views)
    (shadow : Shadow) (objects : Objects) (invariant : RecordedObjects source views shadow objects)
    (owner : RecordOwner) (value : RatchetChain)
    (returned : RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views (.receiveChain owner) objects = some (.chain value)) :
    ∃ origin current, shadow.roots owner = some origin ∧ kernel views owner objects = some current ∧
      value = chainOf source id (receiveInput (isBeacon origin.birth) origin current.refined.control.receive_sequence.val) := by
  cases selected : kernel views owner objects with
  | none => simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.read, selected, Option.map_none, reduceCtorEq] at returned
  | some current =>
    have valueEq : current.refined.receive_chain = value := by
      simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosure.read, selected, Option.map_some, Option.some.injEq, Secret.chain.injEq] using returned
    obtain ⟨origin, recorded, positioned⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.lookup
      source views shadow objects invariant owner current selected
    have concrete := (RawCtxPositionedOwner.positioned_chains source.crypto _ _ current positioned).2
    have originsEq := congrArg Prod.snd (birth_origins source origin.birth)
    have handle := RawCtxSourceLineagePositions.chain_position source id
      (initialReceive (isBeacon origin.birth) (.root origin.birth.root)) current.refined.control.receive_sequence.val
    dsimp only at originsEq
    rw [← originsEq] at handle
    exact ⟨origin, current, recorded, rfl, valueEq.symm.trans (concrete.trans handle.symm)⟩

/-- Actual skipped material belongs to its positive original wire sequence at that same source birth; both key and nonce are retained exactly. -/
theorem skipped (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : AdapterPublicWrapperState.MaterialView mlSource KemSK) (views : AdapterPublicWrapperStorage.Views)
    (shadow : Shadow) (objects : Objects) (invariant : RecordedObjects source views shadow objects)
    (owner : RecordOwner) (sequence : U64) (value : RatchetMaterial)
    (returned : RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views (.skipped owner sequence) objects = some (.material value)) :
    ∃ origin current, shadow.roots owner = some origin ∧ kernel views owner objects = some current ∧
      0 < sequence.val ∧ value = materialOf source id
        (receiveInput (isBeacon origin.birth) origin (sequence.val - 1)) := by
  cases selected : kernel views owner objects with
  | none => simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.read, selected, Option.bind_none, reduceCtorEq] at returned
  | some current =>
    obtain ⟨origin, recorded, positioned⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.lookup
      source views shadow objects invariant owner current selected
    cases found : RawCtxProtocolReveals.skippedKey current sequence with
    | none => simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.read, selected, Option.bind_some, found, reduceCtorEq] at returned
    | some actual =>
      have valueEq : actual = value := by
        simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosure.read, selected, Option.bind_some, found, Option.some.injEq, Secret.material.injEq] using returned
      have lookup : refined.refined_receive_key current.refined sequence = .ok (.Some value) := by
        rw [RawCtxProtocolReveals.skipped_exact, found, valueEq]
      obtain ⟨sendState, receiveState, refined, _aligned⟩ := positioned
      obtain ⟨positive, exactMaterial⟩ := RatchetAccessors.refined_receive_key_is_derived
        (RawCtxPositionedOwner.crypto source.crypto) _ sendState receiveState current refined sequence value lookup
      have originsEq := congrArg Prod.snd (birth_origins source origin.birth)
      have handle := RawCtxSourceLineagePositions.material_position source id
        (initialReceive (isBeacon origin.birth) (.root origin.birth.root)) (sequence.val - 1)
      dsimp only at originsEq
      rw [← originsEq] at handle
      exact ⟨origin, current, recorded, rfl, positive, exactMaterial.trans handle.symm⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads.send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads.send
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads.receive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads.receive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads.skipped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads.skipped
