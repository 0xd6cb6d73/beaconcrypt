-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureBuildWhole
/-! Named query-boundary projections and fixed reply carriers for the final client-generic exports. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}
variable {I : Type} {base : OracleSpec I}

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VQuery VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- The approved known-key mask observes only the original known-seal class. -/
def knownSeen (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (seen : Bool) : Bool :=
  seen || (sealClasses query).2

/-- The mask stamp satisfies the same class condition as every approved stamp. -/
theorem knownSeen_class : ClassDependent knownSeen := by
  intro left right classes seen
  exact congrArg (fun flags => seen || flags.2) classes

/-- Pair the original approved stamp with a query-local known-key observation. -/
def pairKnownSeen {C : Type} (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C)
    (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (before : C × Bool) : C × Bool :=
  (stamp query before.1, knownSeen query before.2)

/-- Pairing preserves the approved class-only dependence without weakening the original stamp condition. -/
theorem pairKnownSeen_class {C : Type} (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C)
    (respects : ClassDependent stamp) : ClassDependent (pairKnownSeen stamp) := by
  intro left right classes before
  exact Prod.ext (respects left right classes before.1) (knownSeen_class left right classes before.2)

/-- Once a known-key seal occurs, later callbacks retain the query-local escape observation. -/
theorem knownSeen_sticky (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) : knownSeen query true = true := by
  simp only [knownSeen, Bool.true_or]

/-- A fresh query-local stamp observes exactly whether its first callback is a known-key seal. -/
theorem knownSeen_fresh (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) :
    knownSeen query false = (sealClasses query).2 := rfl

/-- The approved step mask retains the complete projected result only while no known-key seal occurred. -/
def maskKnownSeen {A : Type} (seen : Bool) (result : A) : Option A :=
  if seen then none else some result

/-- The layer-(a) projection preserves the allocation counter and known state and maps only the named Word/receive copies. -/
def stateProjection {K : Type} (keep : Pqxdh.Bytes → K) (direction : Direction) (position : Nat)
    (before : State n source P KemSK × (Nat × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) :=
  (slotView direction position before.1, before.2.1, before.2.2.1, receiveView keep before.2.2.2)

/-- The stamped projection retains the entire approved stamp as an additional literal coordinate. -/
def stampedStateProjection {K C : Type} (keep : Pqxdh.Bytes → K) (direction : Direction) (position : Nat)
    (before : State n source P KemSK × (Nat × (C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)))) :=
  (slotView direction position before.1, before.2.1, before.2.2.1,
    before.2.2.2.1, receiveView keep before.2.2.2.2)

/-- Packaging the actual public record arguments makes the reply carrier independent of the entering state. -/
abbrev FixedVReply (Kept : Type) (query : VQuery) :=
  (arguments : Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)) ×
    VReplyAt (source := source) (KemSK := KemSK) Kept arguments query

/-- The fixed reply wrapper keeps the actual argument metadata, projected reply and full reached Word state jointly. -/
noncomputable def fixedVResultView {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (direction : Direction) (position : Nat)
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (before : State n source P KemSK) (query : VQuery)
    (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK) :
    FixedVReply (source := source) (KemSK := KemSK) Kept query × SlotViewType n source P KemSK :=
  let viewed := vResultView keep kdf world direction position route frameDecode before query result
  (⟨vRecordArguments (source := source) kdf world direction position route frameDecode query
      (slotView direction position before), viewed.1⟩, viewed.2)

/-- The existing erased interpreter is wrapped in the same fixed reply carrier, with no source inverse or casts. -/
noncomputable def fixedErasedVWork {Kept S : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (handler : QueryImpl (ErasedKnownSpec Kept) (StateT S ProbComp))
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (position : Nat)
    (before : SlotViewType n source P KemSK) (replay : S) (query : VQuery) :
    ProbComp ((FixedVReply (source := source) (KemSK := KemSK) Kept query × SlotViewType n source P KemSK) × S) :=
  (fun result => ((⟨vRecordArguments (source := source) cfg.setup.source world direction position cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query before, result.1.1⟩, result.1.2), result.2)) <$>
    erasedVWork keep handler cfg rootIndex target world stop direction position before replay query

/-- Every original Word query has the existing exact plain law in a fixed reply carrier. -/
theorem fixed_v_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (world : CellService.World) (stop : Direction → Nat)
    (query : VQuery) (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (fixedVResultView keep cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query)
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target query).run before))).run (next, replay) =
      fixedErasedVWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex target world stop direction position
        (slotView direction position before) (next, replay.1, receiveView keep replay.2) query := by
  have mapped := congrArg (Functor.map (fun result =>
    ((Sigma.mk (β := fun arguments => VReplyAt (source := source) (KemSK := KemSK) Kept arguments query) (vRecordArguments (source := source) cfg.setup.source world direction position cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query (slotView direction position before)) result.1.1,
      result.1.2), result.2)))
    (v_all_compiled keep cfg rootIndex target direction position fits decode crypto world stop query before next replay)
  simp only [fixedErasedVWork, Functor.map_map, Prod.map] at mapped ⊢
  convert mapped using 1; rfl

/-- Every original Word query retains the approved stamp in the same fixed reply carrier. -/
theorem fixed_v_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (world : CellService.World) (stop : Direction → Nat)
    (query : VQuery) (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (fixedVResultView keep cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query)
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target query).run before))).run (next, replay) =
      fixedErasedVWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex target world stop direction position
        (slotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) query := by
  have mapped := congrArg (Functor.map (fun result =>
    ((Sigma.mk (β := fun arguments => VReplyAt (source := source) (KemSK := KemSK) Kept arguments query) (vRecordArguments (source := source) cfg.setup.source world direction position cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query (slotView direction position before)) result.1.1,
      result.1.2), result.2)))
    (v_all_compiled_stamped keep stamp respects cfg rootIndex target direction position fits decode crypto world stop query before next replay)
  simp only [fixedErasedVWork, Functor.map_map, Prod.map] at mapped ⊢
  convert mapped using 1; rfl

/-- Projection-equal entering states give the same plain law for every original query in a fixed reply type. -/
theorem per_query_congr {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (world : CellService.World) (stop : Direction → Nat)
    (query : VQuery) (before after : State n source P KemSK) (nextLeft nextRight : Nat)
    (leftReplay rightReplay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (same : stateProjection keep direction position (before, nextLeft, leftReplay) =
      stateProjection keep direction position (after, nextRight, rightReplay)) :
    Prod.map
      (fixedVResultView keep cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query)
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target query).run before))).run (nextLeft, leftReplay) =
    Prod.map
      (fixedVResultView keep cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead after query)
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target query).run after))).run (nextRight, rightReplay) := by
  have slots : slotView direction position before = slotView direction position after := congrArg (fun value => value.1) same
  have counters : nextLeft = nextRight := congrArg (fun value => value.2.1) same
  have reductions : leftReplay.1 = rightReplay.1 := congrArg (fun value => value.2.2.1) same
  have receives : receiveView keep leftReplay.2 = receiveView keep rightReplay.2 := congrArg (fun value => value.2.2.2) same
  rw [fixed_v_compiled keep cfg rootIndex target direction position fits decode crypto world stop,
    fixed_v_compiled keep cfg rootIndex target direction position fits decode crypto world stop]
  rw [slots, counters, reductions, receives]

/-- The approved stamp and every literal counter/replay coordinate are preserved in the same cast-free congruence. -/
theorem per_query_congr_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (world : CellService.World) (stop : Direction → Nat)
    (query : VQuery) (before after : State n source P KemSK) (nextLeft nextRight : Nat)
    (leftReplay rightReplay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))
    (same : stampedStateProjection keep direction position (before, nextLeft, leftReplay) =
      stampedStateProjection keep direction position (after, nextRight, rightReplay)) :
    Prod.map
      (fixedVResultView keep cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query)
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target query).run before))).run (nextLeft, leftReplay) =
    Prod.map
      (fixedVResultView keep cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead after query)
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target query).run after))).run (nextRight, rightReplay) := by
  have slots : slotView direction position before = slotView direction position after := congrArg (fun value => value.1) same
  have counters : nextLeft = nextRight := congrArg (fun value => value.2.1) same
  have stamps : leftReplay.1 = rightReplay.1 := congrArg (fun value => value.2.2.1) same
  have reductions : leftReplay.2.1 = rightReplay.2.1 := congrArg (fun value => value.2.2.2.1) same
  have receives : receiveView keep leftReplay.2.2 = receiveView keep rightReplay.2.2 := congrArg (fun value => value.2.2.2.2) same
  rw [fixed_v_compiled_stamped keep stamp respects cfg rootIndex target direction position fits decode crypto world stop,
    fixed_v_compiled_stamped keep stamp respects cfg rootIndex target direction position fits decode crypto world stop]
  rw [slots, counters, stamps, reductions, receives]

/-- The initial step premise concerns only the two payloads, for every public encoded identifier. -/
def PayloadAgree {K : Type} (keep : Pqxdh.Bytes → K) (left right : Pqxdh.Bytes) : Prop :=
  ∀ keyId : Nat, keep (Pqxdh.LE64 keyId ++ left) = keep (Pqxdh.LE64 keyId ++ right)

/-- The initial payload view satisfies the payload-only step premise whenever suffix lengths agree. -/
theorem payloadKeep_agree_of_length (left right : Pqxdh.Bytes) (lengths : left.length = right.length) :
    PayloadAgree payloadKeep left right := by
  intro keyId
  simp only [payloadKeep, List.length_append, lengths, List.take_append, Pqxdh.LE64_length,
    Nat.sub_self, List.take_zero, List.append_nil]

/-- Every transcript and read request retains its literal original reply under the layer-(a) projection. -/
theorem read_clause {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (world : CellService.World) (stop : Direction → Nat)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before after : State n source P KemSK) (nextLeft nextRight : Nat)
    (leftReplay rightReplay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (same : stateProjection keep direction position (before, nextLeft, leftReplay) =
      stateProjection keep direction position (after, nextRight, rightReplay)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target (.read transcript request)).run before))).run (nextLeft, leftReplay) =
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target (.read transcript request)).run after))).run (nextRight, rightReplay) := by
  have slots : slotView direction position before = slotView direction position after := congrArg (fun value => value.1) same
  have counters : nextLeft = nextRight := congrArg (fun value => value.2.1) same
  have reductions : leftReplay.1 = rightReplay.1 := congrArg (fun value => value.2.2.1) same
  have receives : receiveView keep leftReplay.2 = receiveView keep rightReplay.2 := congrArg (fun value => value.2.2.2) same
  rw [nonlow_read_compiled keep cfg rootIndex target direction position fits decode crypto world stop,
    nonlow_read_compiled keep cfg rootIndex target direction position fits decode crypto world stop]
  rw [slots, counters, reductions, receives]

/-- The same unrestricted read clause keeps the entire approved stamp and literal read reply jointly. -/
theorem read_clause_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (world : CellService.World) (stop : Direction → Nat)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before after : State n source P KemSK) (nextLeft nextRight : Nat)
    (leftReplay rightReplay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))
    (same : stampedStateProjection keep direction position (before, nextLeft, leftReplay) =
      stampedStateProjection keep direction position (after, nextRight, rightReplay)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target (.read transcript request)).run before))).run (nextLeft, leftReplay) =
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target (.read transcript request)).run after))).run (nextRight, rightReplay) := by
  have slots : slotView direction position before = slotView direction position after := congrArg (fun value => value.1) same
  have counters : nextLeft = nextRight := congrArg (fun value => value.2.1) same
  have stamps : leftReplay.1 = rightReplay.1 := congrArg (fun value => value.2.2.1) same
  have reductions : leftReplay.2.1 = rightReplay.2.1 := congrArg (fun value => value.2.2.2.1) same
  have receives : receiveView keep leftReplay.2.2 = receiveView keep rightReplay.2.2 := congrArg (fun value => value.2.2.2.2) same
  rw [nonlow_read_compiled_stamped keep stamp respects cfg rootIndex target direction position fits decode crypto world stop,
    nonlow_read_compiled_stamped keep stamp respects cfg rootIndex target direction position fits decode crypto world stop]
  rw [slots, counters, stamps, reductions, receives]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.knownSeen' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.knownSeen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.knownSeen_class' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.knownSeen_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pairKnownSeen' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pairKnownSeen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pairKnownSeen_class' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pairKnownSeen_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.knownSeen_sticky' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.knownSeen_sticky

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.knownSeen_fresh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.knownSeen_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskKnownSeen' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskKnownSeen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stateProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stateProjection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stampedStateProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stampedStateProjection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.FixedVReply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.FixedVReply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixedVResultView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixedVResultView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixedErasedVWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixedErasedVWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixed_v_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixed_v_compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixed_v_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixed_v_compiled_stamped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.per_query_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.per_query_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.per_query_congr_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.per_query_congr_stamped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.PayloadAgree' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.PayloadAgree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payloadKeep_agree_of_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payloadKeep_agree_of_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_clause' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_clause

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_clause_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_clause_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.knownSeen includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sealClasses]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pairKnownSeen includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.knownSeen]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.pairKnownSeen_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.knownSeen_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stateProjection includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.receiveView]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stampedStateProjection includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slotView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.receiveView]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixedVResultView includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.vResultView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.vRecordArguments]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixedErasedVWork includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedVWork]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixed_v_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.v_all_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixed_v_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.v_all_compiled_stamped]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.per_query_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixed_v_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.per_query_congr_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fixed_v_compiled_stamped]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_clause includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_clause_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
