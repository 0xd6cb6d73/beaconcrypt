-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureInitialCell

/-! The actual initial suffix projects its completion, detached owners, metadata, observations and complete reached Word together. Its original parser/hash/cache/mask work is retained, and the same actual first-step result supplies selected byte admission internally. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The literal original payload callback retains its single CTX opening, full hash commit, actual ABI result and reached current mask. -/
theorem payload_masked_native_run (material : Slot) (prepared : U64) (payload : Slice U8)
    (context : record.OpenFrameContext) (before : State n source P KemSK) :
    (InitialOpening.payloadMaskedWord material prepared payload context).run before =
      (fun reply => (RegistrationAuthenticationShared.openedBytes reply,
        maskCurrentSlotState (replaceRecord
          (match RawCtxFrameDecoding.fromPayload (TranscriptAuthParts.absSlice payload) with
          | none => before.1.1.server.world.world
          | some _ => InitialOpening.afterPayloadHash material prepared context before.1.1.server.world.world) before))) <$>
        simulateQ ctxQueries (Material.openingCall (InitialOpening.payloadInput material prepared payload context)) := by
  rw [InitialOpening.payloadMaskedWord, finish_native_run]
  have abi : (InitialOpening.payloadAbiWord material prepared payload context).run before =
      (fun result => (RegistrationAuthenticationShared.openedBytes result.1, result.2)) <$>
        (InitialOpening.payloadWord material prepared payload context).run before :=
    StateT.run_map _ _ _
  rw [abi, InitialOpening.payloadWord, world_work_run]
  simp only [InitialOpening.payloadWorld, StateT.run, bind_pure_comp, Functor.map_map]
  rfl

/-- The actual hash metadata and current mask leave every detached owner's selection classification unchanged. -/
theorem payload_masked_owners (direction : Direction) (position : Nat)
    (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : State n source P KemSK) (owners : RegistrationNativeBeaconFrontend.State source) :
    projectedOwners direction position
      (maskCurrentSlotState (replaceRecord
        (match RawCtxFrameDecoding.fromPayload (TranscriptAuthParts.absSlice payload) with
        | none => before.1.1.server.world.world
        | some _ => InitialOpening.afterPayloadHash material prepared context before.1.1.server.world.world) before)).1.1 owners =
      projectedOwners direction position before.1.1 owners := by
  cases parsed : RawCtxFrameDecoding.fromPayload (TranscriptAuthParts.absSlice payload) <;> rfl

/-- Project the actual complete initial-opening result and its detached locals against their SAME reached physical state. -/
def projectInitialLocals (direction : Direction) (position : Nat)
    (result : ((FinishOpened × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)) :=
  (((openingInstallView direction position result.1.1.1,
      projectedOwners direction position result.2.2.1.1 result.1.1.2), result.1.2),
    (result.2.1, slotView direction position result.2.2))

/-- The actual suffix's output map retains original marker metadata and observations beside the same completion and reached Word view. -/
noncomputable def initialSuffixPost {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (first second next : ChainH) (material : Slot) (context : record.OpenFrameContext)
    (owners : List (OwnerViewType n source P)) (environment : Env)
    (observations : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle))
    (result : PayloadAbiReply Kept material × SlotViewType n source P KemSK) :=
  (((erasedMaterialCompletion keep direction position
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPublic.template ready)
      second first next material context result.1, owners),
    InitialOpening.afterPayloadEnv environment material 1#u64 context), (observations, result.2))

/-- The actual deterministic initial material and the entered/reached full Word result supply the suffix projection internally, including EVERY absent or rejected optional reply. -/
theorem initial_suffix_free_view {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reference : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)
    (first second : ChainH)
    (found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf reference = some (first, second))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    projectInitialLocals direction position <$>
      ((((InitialOpening.payloadSuffix ready second first
        (actualCellStep kdf world direction position first).1
        (actualCellStep kdf world direction position first).2 context).run owners).run environment).run before) =
      initialSuffixPost (source := source) keep direction position ready first second
        (actualCellStep kdf world direction position first).1
        (actualCellStep kdf world direction position first).2 context
        (projectedOwners direction position before.2.1.1 owners) environment before.1 <$>
      (Prod.map (payloadAbiReplyView keep (actualCellStep kdf world direction position first).2)
          (slotView direction position) <$>
        ((InitialOpening.payloadMaskedWord (actualCellStep kdf world direction position first).2
          1#u64 ready.applicationCiphertext context).run before.2)) := by
  have called := payload_masked_native_run (source := source)
    (actualCellStep kdf world direction position first).2 1#u64 ready.applicationCiphertext context before.2
  simp only [StateT.run] at called
  simp only [InitialOpening.payloadSuffix, StateT.run, called, Functor.map_map]
  apply congrArg (fun post => post <$> simulateQ ctxQueries
    (Material.openingCall (InitialOpening.payloadInput
      (actualCellStep kdf world direction position first).2 1#u64 ready.applicationCiphertext context)))
  funext reply
  simp only [projectInitialLocals, initialSuffixPost, Prod.map_apply]
  rw [actual_first_completion_view keep kdf world direction position fits reference first second found]
  rw [payload_masked_owners]

/-- The canonical actual suffix consumes the same erased payload once and returns complete projected locals, metadata, observations and reached Word together. -/
noncomputable def erasedInitialSuffix {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (first second next : ChainH) (material : Slot) (context : record.OpenFrameContext)
    (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK) :=
  initialSuffixPost (source := source) keep direction position ready first second next material context owners environment before.1 <$>
    (erasedPayloadMaskedWord (source := source) keep material 1#u64 ready.applicationCiphertext context).run before.2

/-- The complete actual initial suffix commutes jointly with compiled random replay and every reached detached/local/Word coordinate. -/
theorem initial_suffix_compiled_view {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reference : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)
    (first second : ChainH)
    (found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf reference = some (first, second))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (projectInitialLocals direction position) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((InitialOpening.payloadSuffix ready second first
            (actualCellStep kdf world direction position first).1
            (actualCellStep kdf world direction position first).2 context).run owners).run environment).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedInitialSuffix (source := source) keep direction position ready first second
        (actualCellStep kdf world direction position first).1
        (actualCellStep kdf world direction position first).2 context
        (projectedOwners direction position before.2.1.1 owners) environment
        (before.1, slotView direction position before.2))).run (next, (replay.1, receiveView keep replay.2)) := by
  have map_apply {A B S : Type} (post : A → B) (work : StateT S ProbComp A) (state : S) :
      (post <$> work) state = (fun result => (post result.1, result.2)) <$> work state :=
    StateT.run_map post work state
  have map_eta {A B E F : Type} (left : A → E) (right : B → F) :
      Prod.map left right = (fun result => (left result.1, right result.2)) := by
    funext result
    cases result
    rfl
  have initialRaw := congrArg (fun work => (simulateQ (randomKnownReduction decode crypto)
    (simulateQ (evaluateCells kdf world stop direction position) work)).run (next, replay))
    (initial_suffix_free_view keep kdf world direction position fits reference first second found ready context owners environment before)
  have initial := congrArg (Functor.map (Prod.map id (Prod.map id (Prod.map id (receiveView keep))))) initialRaw
  have law := payload_masked_compiled_view keep direction position fits decode crypto kdf world stop
    (actualCellStep kdf world direction position first).2 1#u64 ready.applicationCiphertext context before.2 next replay
  have mapped := congrArg (Functor.map (Prod.map
    (initialSuffixPost (source := source) keep direction position ready first second
      (actualCellStep kdf world direction position first).1
      (actualCellStep kdf world direction position first).2 context
      (projectedOwners direction position before.2.1.1 owners) environment before.1) id)) law
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at initial mapped
  simpa only [erasedInitialSuffix, simulateQ_map, StateT.run_map, StateT.run, map_apply,
    Functor.map_map, Function.comp_def, map_eta, id_eq] using initial.trans mapped

/-- The identical complete suffix preserves the approved dynamic class stamp and BOTH counters with the same full projected result. -/
theorem initial_suffix_compiled_stamped_view {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reference : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)
    (first second : ChainH)
    (found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf reference = some (first, second))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (projectInitialLocals direction position) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((InitialOpening.payloadSuffix ready second first
            (actualCellStep kdf world direction position first).1
            (actualCellStep kdf world direction position first).2 context).run owners).run environment).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedInitialSuffix (source := source) keep direction position ready first second
        (actualCellStep kdf world direction position first).1
        (actualCellStep kdf world direction position first).2 context
        (projectedOwners direction position before.2.1.1 owners) environment
        (before.1, slotView direction position before.2))).run
          (next, (replay.1, replay.2.1, receiveView keep replay.2.2)) := by
  have map_apply {A B S : Type} (post : A → B) (work : StateT S ProbComp A) (state : S) :
      (post <$> work) state = (fun result => (post result.1, result.2)) <$> work state :=
    StateT.run_map post work state
  have map_eta {A B E F : Type} (left : A → E) (right : B → F) :
      Prod.map left right = (fun result => (left result.1, right result.2)) := by
    funext result
    cases result
    rfl
  have initialRaw := congrArg (fun work => (simulateQ (stampedKnownReduction stamp decode crypto)
    (simulateQ (evaluateCells kdf world stop direction position) work)).run (next, replay))
    (initial_suffix_free_view keep kdf world direction position fits reference first second found ready context owners environment before)
  have initial := congrArg (Functor.map (Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))))) initialRaw
  have law := payload_masked_compiled_stamped_view keep direction position fits stamp respects decode crypto kdf world stop
    (actualCellStep kdf world direction position first).2 1#u64 ready.applicationCiphertext context before.2 next replay
  have mapped := congrArg (Functor.map (Prod.map
    (initialSuffixPost (source := source) keep direction position ready first second
      (actualCellStep kdf world direction position first).1
      (actualCellStep kdf world direction position first).2 context
      (projectedOwners direction position before.2.1.1 owners) environment before.1) id)) law
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at initial mapped
  simpa only [erasedInitialSuffix, simulateQ_map, StateT.run_map, StateT.run, map_apply,
    Functor.map_map, Function.comp_def, map_eta, id_eq] using initial.trans mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_native_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_native_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_owners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectInitialLocals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectInitialLocals
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialSuffixPost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialSuffixPost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_suffix_free_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_suffix_free_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialSuffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialSuffix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_suffix_compiled_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_suffix_compiled_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_suffix_compiled_stamped_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_suffix_compiled_stamped_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_native_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_native_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_suffix_free_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_first_completion_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_suffix_compiled_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_compiled_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_suffix_compiled_stamped_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_compiled_stamped_view]
