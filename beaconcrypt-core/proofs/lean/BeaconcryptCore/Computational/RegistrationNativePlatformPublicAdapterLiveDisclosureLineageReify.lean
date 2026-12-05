-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend
/-! The same current source kernel is reified into private root-relative handles using only its source counters, control and occupied slot tags. Its actual chain/material bytes are proved to be the interpretation of those handles, including every skipped slot; aliases require no inverse map. The maintained source RecordedObjects supplies its own birth and orientation. These are operational source facts, before any selected-key security switch. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify
open BeaconcryptCore.Refinement
open RawCtxSourceChainHandles RawCtxMaterialInterpretation
open RawCtxSourceLineagePositions (inputAt)
variable {Atom : Type}

def slot (origin : Chain Atom) : core.option.Option (refined.CachedReceiveKey RatchetMaterial) →
    core.option.Option (refined.CachedReceiveKey (Chain Atom))
  | .None => .None
  | .Some cached => .Some ⟨cached.sequence, inputAt origin (cached.sequence.val - 1)⟩

def handles (send receive : Chain Atom) (entry : ConcreteRatchetKernel) : HandleKernel Atom :=
  ⟨entry.refined.control, inputAt send entry.refined.control.send_sequence.val,
    inputAt receive entry.refined.control.receive_sequence.val, mapArray (slot receive) entry.refined.receive_slots⟩

/-- Every actual source slot, both chains and the complete source control are recovered from counter/tag handles; no source byte injectivity is needed. -/
theorem kernel (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (roots : Atom → RatchetChain)
    (send receive : Chain Atom) (entry : ConcreteRatchetKernel)
    (positioned : RawCtxPositionedOwner.Positioned source.crypto (chainOf source roots send) (chainOf source roots receive) entry) :
    nativeKernel source roots (handles send receive entry) = entry := by
  have slots : mapArray (mapOption (mapCached (materialOf source roots)))
      (mapArray (slot receive) entry.refined.receive_slots) = entry.refined.receive_slots := by
    apply array_ext
    intro index bounded
    rw [mapArray_get _ _ index bounded, mapArray_get _ _ index bounded]
    by_cases live : index < entry.refined.control.receive_cache.len.val
    · obtain ⟨cached, stored, _positive, _past, material⟩ := RawCtxPositionedOwner.positioned_slot
        source.crypto (chainOf source roots send) (chainOf source roots receive) entry positioned index live
      rw [stored]
      simp only [slot, mapOption, mapCached]
      congr 2
      exact (RawCtxSourceLineagePositions.material_position source roots receive (cached.sequence.val - 1)).trans material.symm
    · obtain ⟨_send, _receive, refined, _⟩ := positioned
      rw [refined.slotsAboveLenEmpty index (by omega) bounded]
      rfl
  have chains := RawCtxPositionedOwner.positioned_chains source.crypto
    (chainOf source roots send) (chainOf source roots receive) entry positioned
  change (⟨⟨entry.refined.control, chainOf source roots (inputAt send entry.refined.control.send_sequence.val),
    chainOf source roots (inputAt receive entry.refined.control.receive_sequence.val),
    mapArray (mapOption (mapCached (materialOf source roots)))
      (mapArray (slot receive) entry.refined.receive_slots)⟩⟩ : ConcreteRatchetKernel) = entry
  rw [slots, RawCtxSourceLineagePositions.chain_position, RawCtxSourceLineagePositions.chain_position,
    ← chains.1, ← chains.2]


open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Origin Birth)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads (isBeacon)
open RawCtxChainInitialization (initialSend initialReceive)

def birthSend (origin : Origin) : Chain RatchetChain := initialSend (isBeacon origin.birth) (.root origin.birth.root)
def birthReceive (origin : Origin) : Chain RatchetChain := initialReceive (isBeacon origin.birth) (.root origin.birth.root)

def atOrigin (origin : Origin) (entry : ConcreteRatchetKernel) : HandleKernel RatchetChain :=
  handles (birthSend origin) (birthReceive origin) entry

private theorem birth_origins (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (origin : Origin) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins source origin.birth =
      (chainOf source id (birthSend origin), chainOf source id (birthReceive origin)) := by
  rcases origin with ⟨callback, birth⟩
  cases birth <;> rfl

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : BeaconcryptCore.Refinement.AdapterInitEdPrimitive.Operations]
variable {R : Type}

/-- The maintained current-source invariant supplies the actual birth and exact whole handle kernel internally, including all other-direction and skipped fields. -/
theorem recorded (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (views : BeaconcryptCore.Refinement.AdapterPublicWrapperStorage.Views)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (invariant : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.RecordedObjects source views shadow objects)
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) (entry : ConcreteRatchetKernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner objects = some entry) :
    ∃ origin, shadow.roots owner = some origin ∧ nativeKernel source id (atOrigin origin entry) = entry := by
  obtain ⟨origin, root, positioned⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.lookup
    source views shadow objects invariant owner entry selected
  have birth := birth_origins source origin
  rw [birth] at positioned
  exact ⟨origin, root, kernel source id (birthSend origin) (birthReceive origin) entry positioned⟩


variable {I KemSK Reader Response P E Metadata A : Type} {base : OracleSpec I}

def ownerState (origin : Origin) (before : RawCtxWholeOwner.OwnerState Metadata) :
    RawCtxChainOwner.State (HandleKernel RatchetChain) Metadata :=
  ⟨atOrigin origin before.owner.kernel, before.owner.expectedSender, before.owner.associatedData,
    before.owner.metadata, before.rawAttempts⟩

omit material platform ed in
private theorem owner_state (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (origin : Origin)
    (before : RawCtxWholeOwner.OwnerState Metadata)
    (same : nativeKernel source id (atOrigin origin before.owner.kernel) = before.owner.kernel) :
    RawCtxChainOwner.nativeState (nativeKernel source id) (ownerState origin before) = before := by
  change (⟨⟨nativeKernel source id (atOrigin origin before.owner.kernel), before.owner.expectedSender,
    before.owner.associatedData, before.owner.metadata⟩, before.rawAttempts⟩ : RawCtxWholeOwner.OwnerState Metadata) = before
  rw [same]

/-- The complete actual mixed owner callback obtains its own exact rooted handle state before running either source direction. All source refusals, optional replies, cache, counters and real allocator state remain. -/
theorem owner (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (views : AdapterPublicWrapperStorage.Views)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (invariant : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.RecordedObjects setup.source views shadow objects)
    (address : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (sender : U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RawCtxWholeOwner.OwnerState Metadata)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views address objects = some before.owner.kernel) :
    ∃ origin, shadow.roots address = some origin ∧
      simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve)
        ((RawCtxMixedOwner.ownerImpl sender decode query).run before) =
      Prod.map id (RawCtxChainOwner.nativeState (nativeKernel setup.source id)) <$>
        (RawCtxChainOwner.ownerImpl
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.calls setup codec reserve id)
          sender decode query).run (ownerState origin before) := by
  obtain ⟨origin, root, same⟩ := recorded setup.source views shadow objects invariant address before.owner.kernel selected
  refine ⟨origin, root, ?_⟩
  have associated := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.owner
    setup codec reserve id sender decode query (ownerState origin before)
  rw [owner_state setup.source origin before same] at associated
  exact associated

/-- Reification supplies the starting rooted kernel internally for an arbitrary adaptive mixed-owner suffix, without an assumed source/native program equation. -/
theorem program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (views : AdapterPublicWrapperStorage.Views)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (invariant : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.RecordedObjects setup.source views shadow objects)
    (address : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (sender : U64) (decode : RawCtxReceive.FrameDecoder) (work : OracleComp RawCtxMixedOwner.SourceSpec A)
    (before : RawCtxWholeOwner.OwnerState Metadata)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views address objects = some before.owner.kernel) :
    ∃ origin, shadow.roots address = some origin ∧
      simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve)
        ((simulateQ (RawCtxMixedOwner.ownerImpl sender decode) work).run before) =
      Prod.map id (RawCtxChainOwner.nativeState (nativeKernel setup.source id)) <$>
        (simulateQ (RawCtxChainOwner.ownerImpl
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.calls setup codec reserve id)
          sender decode) work).run (ownerState origin before) := by
  obtain ⟨origin, root, same⟩ := recorded setup.source views shadow objects invariant address before.owner.kernel selected
  refine ⟨origin, root, ?_⟩
  have associated := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.program
    setup codec reserve id sender decode work (ownerState origin before)
  rw [owner_state setup.source origin before same] at associated
  exact associated


/-- The literal current SDK source send obtains its actual birth/whole handle kernel from the maintained source objects, with all source outcomes and the current stateful writer retained. -/
theorem sdk_send [primitives : AdapterSealPrimitive.Operations] [FrameDispatchFallback.Operations]
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (views : AdapterPublicWrapperStorage.Views)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (invariant : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.RecordedObjects setup.source views shadow objects)
    (address : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (before : RawCtxWholeOwner.OwnerState Metadata)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views address objects = some before.owner.kernel)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (failure : primitives.Error) (erased : commitment.CommitmentTranscript)
    (plaintext : Slice U8) (sender : U64) (associated : Array U8 151#usize)
    (sameAD : before.owner.associatedData = PqxdhRefinement.absBytes associated) :
    ∃ origin, shadow.roots address = some origin ∧
      (RegistrationNativePlatformOrdinarySourceReceiptOwner.ownerResult before ∘
        RegistrationNativePlatformOrdinarySourceReceipt.abstractOutput) <$>
        RegistrationNativePlatformExtractedSdkOrdinaryDriver.send setup codec reserve view failure erased before.owner.kernel
          ⟨plaintext, .None, associated, before.owner.expectedSender, sender, .Frame⟩ =
      .ok <$> (Prod.map id (RawCtxChainOwner.nativeState (nativeKernel setup.source id)) <$>
        (RawCtxChainOwner.sendOwner (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.calls setup codec reserve id)
          sender (TranscriptAuthParts.absSlice plaintext)).run (ownerState origin before)) := by
  obtain ⟨origin, root, same⟩ := recorded setup.source views shadow objects invariant address before.owner.kernel selected
  refine ⟨origin, root, ?_⟩
  have associatedSource := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.sdk_send
    setup codec reserve id length view converted failure erased (ownerState origin before) plaintext sender associated sameAD
  rw [owner_state setup.source origin before same] at associatedSource
  change _ = _ at associatedSource
  simpa only [ownerState, same] using associatedSource

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify.kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify.kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify.recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify.recorded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify.owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify.owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify.sdk_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify.sdk_send
