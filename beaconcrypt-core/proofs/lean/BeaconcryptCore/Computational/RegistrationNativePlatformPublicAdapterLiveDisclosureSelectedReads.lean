-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure
import BeaconcryptCore.Computational.RawCtxSelectedMessageReveals
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness
/-! Current source record disclosures read the same opaque selected-material kernel as the dynamic record compiler. Known chains and complete known skipped material are emitted exactly; an unavailable selected key stops before disclosure. Such a stopped read makes the actual reconstruction-aware material freshness false, under every owner/direction/sequence alias. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput)
open RawCtxSelectedMessageKey (Slot)
open RawCtxSelectedMessageReveals (Kernel nativeKernel)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Secret RecordOwner Request)
variable {source : RegistrationNativeMldsa.Source} {KemSK R : Type}

inductive Kind where
  | sendChain
  | receiveChain
  | skipped (sequence : U64)

inductive Value where
  | chain (value : RatchetChain)
  | material (slot : Slot)

def request (owner : RecordOwner) : Kind → Request
  | .sendChain => .sendChain owner
  | .receiveChain => .receiveChain owner
  | .skipped sequence => .skipped owner sequence

noncomputable def reply : Kind → Option Kernel → Option Value
  | _, none => none
  | .sendChain, some current => some (.chain current.send_chain)
  | .receiveChain, some current => some (.chain current.receive_chain)
  | .skipped sequence, some current => match RawCtxSelectedMessageReveals.skipped current sequence with
    | .None => none
    | .Some slot => some (.material slot)

def interpret (key : RootOutput) : Option Value → Option (Secret source KemSK)
  | none => none
  | some (.chain value) => some (.chain value)
  | some (.material slot) => some (.material (RawCtxSelectedMessageKey.interpret key slot))

def emit : Option Value → Option (Option (Secret source KemSK))
  | none => some none
  | some (.chain value) => some (some (.chain value))
  | some (.material (.known material)) => some (some (.material material))
  | some (.material (.hidden _)) => none

/-- Emission needs no selected key and returns the exact optional complete source secret whenever it succeeds. -/
theorem emit_exact (key : RootOutput) (value : Option Value) (actual : Option (Secret source KemSK))
    (emitted : emit value = some actual) : interpret key value = actual := by
  cases value with
  | none => exact Option.some.inj emitted
  | some value => cases value with
    | chain value => exact Option.some.inj emitted
    | material slot => cases slot with
      | known material => exact Option.some.inj emitted
      | hidden nonce => cases emitted

/-- A stopped source read is exactly a successful selected-material slot lookup, retaining its real nonce. -/
theorem stopped_iff (value : Option Value) :
    emit (source := source) (KemSK := KemSK) value = none ↔ ∃ nonce, value = some (.material (.hidden nonce)) := by
  cases value with
  | none => simp [emit]
  | some value => cases value with
    | chain value => simp [emit]
    | material slot => cases slot <;> simp [emit]

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

/-- Actual current source getters commute with selected-material interpretation, retaining missing-owner, inactive and malformed-slot rejection. -/
theorem source_read (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (owner : RecordOwner)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (key : RootOutput) (kind : Kind) (currentKernel : Option Kernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner objects = currentKernel.map (nativeKernel key)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views (request owner kind) objects = interpret key (reply kind currentKernel) := by
  cases currentKernel with
  | none => cases kind <;> simp only [request, RegistrationNativePlatformPublicAdapterLiveDisclosure.read,
      selected, Option.map_none, Option.bind_none, reply, interpret]
  | some current => cases kind with
    | sendChain => simp only [request, RegistrationNativePlatformPublicAdapterLiveDisclosure.read, selected,
        Option.map_some, reply, interpret]; rfl
    | receiveChain => simp only [request, RegistrationNativePlatformPublicAdapterLiveDisclosure.read, selected,
        Option.map_some, reply, interpret]; rfl
    | skipped sequence =>
      simp only [request]
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosure.skipped_exact view views owner objects
        (nativeKernel key current) sequence selected, RawCtxSelectedMessageReveals.skipped_map]
      cases found : RawCtxSelectedMessageReveals.skipped current sequence <;>
        simp only [reply, found, interpret, RawCtxMaterialInterpretation.mapOption]

/-- Every admitted compiled read returns exactly the actual source getter, including its original optional result and full material. -/
theorem source_admitted (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (owner : RecordOwner)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (key : RootOutput) (kind : Kind) (currentKernel : Option Kernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner objects = currentKernel.map (nativeKernel key))
    (actual : Option (Secret source KemSK)) (emitted : emit (reply kind currentKernel) = some actual) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views (request owner kind) objects = actual :=
  (source_read view views owner objects key kind currentKernel selected).trans (emit_exact key _ actual emitted)

variable {n : Nat} {P : Type}

/-- Admitted reads preserve the literal complete source state and append the exact original read receipt; only their ordinary history advances. -/
theorem operation_admitted (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (owner : RecordOwner) (key : RootOutput) (kind : Kind)
    (currentKernel : Option Kernel)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
      (P × RegistrationNativePlatformPublicAdapterLiveDisclosure.History source KemSK))
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before) = currentKernel.map (nativeKernel key))
    (actual : Option (Secret source KemSK)) (emitted : emit (reply kind currentKernel) = some actual) :
    RegistrationNativePlatformPublicAdapterSourceRuntime.run
      (RegistrationNativePlatformPublicAdapterLiveDisclosure.operation view views (request owner kind)) before = pure
      (.ok (actual, RegistrationNativePlatformPublicAdapterSourceRuntime.objects before), before.backend.1,
        before.backend.2.1, RegistrationNativePlatformPublicAdapterLiveDisclosure.note (request owner kind) actual before.backend.2.2) := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosure.read_step,
    source_admitted view views owner _ key kind currentKernel selected actual emitted]

/-- Withholding an unavailable selected material occurs only on an actual source key disclosure, which permanently violates reconstruction-aware freshness under every byte alias. -/
theorem source_stopped (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (owner : RecordOwner)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (key : RootOutput) (kind : Kind) (currentKernel : Option Kernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner objects = currentKernel.map (nativeKernel key))
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Timed
      (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Rule source KemSK)))
    (facts : List (RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Timed
      (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Value source KemSK)))
    (target : RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.Target source)
    (reads : List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK))
    (receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK)
    (present : receipt ∈ reads)
    (returned : receipt.reply = RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views (request owner kind) objects)
    (protectedKey : RawCtxFreshChainCut.concreteChain key ∈
      RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.blocked crypto target)
    (stopped : emit (source := source) (KemSK := KemSK) (reply kind currentKernel) = none) :
    ¬ RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Fresh crypto rules facts target reads := by
  obtain ⟨nonce, hidden⟩ := (stopped_iff (reply kind currentKernel)).mp stopped
  have actual := source_read view views owner objects key kind currentKernel selected
  rw [hidden] at actual
  intro fresh
  apply fresh.1 (RawCtxFreshChainCut.concreteChain key) protectedKey
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Derivable.given
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.normalized_known
    (RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.all facts) reads receipt present
  rw [returned, actual]
  simp only [interpret, RawCtxSelectedMessageKey.interpret,
    RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.normalize,
    RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.recordValues, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false]
  right
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.emit_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.emit_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.stopped_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.stopped_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.source_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.source_read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.source_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.source_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.operation_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.operation_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.source_stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.source_stopped
