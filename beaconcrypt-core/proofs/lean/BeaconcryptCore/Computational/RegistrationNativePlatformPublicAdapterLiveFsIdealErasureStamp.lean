-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureReplay
/-! The original known-key reduction forwards only coin and public-hash queries into the selected random-replay handler. Its local real known-key work and complete returned entries remain unchanged. The eventual counter stamp follows the actual selected-seal/known-key-seal classes. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxSharedHash (HashSpec)

/-- Only the original coin/hash forwarding boundary is used by real known-key work. -/
noncomputable def erasedHashImpl {K : Type} (keep : Pqxdh.Bytes → K) (decode : RawDecoder) :
    QueryImpl HashSpec (StateT (ReplayView K) ProbComp)
  | .inl coin => erasedImpl keep decode (.inl (.inl coin))
  | .inr hash => erasedImpl keep decode (.inl (.inr (.inl hash)))

/-- A forwarded known-key query preserves the actual full reply and projected receive state jointly. -/
theorem forwarded_query_view {K : Type} (keep : Pqxdh.Bytes → K) (decode : RawDecoder)
    (query : HashSpec.Domain) (before : ReceiveState) :
    Prod.map id (receiveView keep) <$>
        ((PqxdhRecordLiftCtxRandom.randomReplayImpl decode) ∘ₛ AdaptiveCtxSharedTarget.forward) query before =
      erasedHashImpl keep decode query (receiveView keep before) := by
  cases query with
  | inl coin =>
    simp [QueryImpl.compose, AdaptiveCtxSharedTarget.forward, PqxdhRecordLiftCtxRandom.randomReplayImpl,
      erasedHashImpl, erasedImpl, bind_pure_comp, Functor.map_map]
  | inr hash =>
    simpa [QueryImpl.compose, AdaptiveCtxSharedTarget.forward, erasedHashImpl, erasedImpl,
      PqxdhRecordLiftCtxRandom.randomReplayImpl] using random_public_view keep hash before

/-- Arbitrary real known-key local work has the same joint full result and projected replay state. -/
theorem forwarded_program_view {K : Type} {Value : Type} (keep : Pqxdh.Bytes → K) (decode : RawDecoder)
    (work : OracleComp HashSpec Value) (before : ReceiveState) :
    Prod.map id (receiveView keep) <$>
        (simulateQ ((PqxdhRecordLiftCtxRandom.randomReplayImpl decode) ∘ₛ AdaptiveCtxSharedTarget.forward) work).run before =
      (simulateQ (erasedHashImpl keep decode) work).run (receiveView keep before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq
    ((PqxdhRecordLiftCtxRandom.randomReplayImpl decode) ∘ₛ AdaptiveCtxSharedTarget.forward)
    (erasedHashImpl keep decode) (receiveView keep) (forwarded_query_view keep decode) work before

/-- The original dynamic reduction state is kept verbatim beside the erased selected receive state. -/
abbrev ReductionView (K : Type) := AdaptiveCtxDynamicKnownKeys.ReductionState × ReplayView K

/-- Known requests retain their entire original fields and dependent replies. -/
abbrev ErasedDynamicSpec (K : Type) := ErasedSpec K + AdaptiveCtxDynamicKnownKeys.KnownSpec

/-- Only selected query coordinates change in the actual dynamic interface. -/
def eraseDynamicQuery {K : Type} (keep : Pqxdh.Bytes → K) :
    AdaptiveCtxDynamicKnownKeys.Spec.Domain → (ErasedDynamicSpec K).Domain
  | .inl selected => .inl (eraseQuery keep selected)
  | .inr known => .inr known

/-- All known-key replies remain verbatim; selected raw replies use keep. -/
def eraseDynamicReply {K : Type} (keep : Pqxdh.Bytes → K) (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) :
    AdaptiveCtxDynamicKnownKeys.Spec.Range query → (ErasedDynamicSpec K).Range (eraseDynamicQuery keep query) :=
  match query with
  | .inl selected => eraseReply keep selected
  | .inr _ => id

/-- Public query history depends on the unchanged hash input alone. -/
def erasedNextPublic {K : Type} (query : (ErasedSpec K).Domain) (history : List Pqxdh.Bytes) : List Pqxdh.Bytes :=
  match query with
  | .inl (.inr (.inl hash)) => hash.2 :: history
  | _ => history

/-- Selected input erasure preserves the exact original public-history update. -/
theorem erasedNextPublic_erase {K : Type} (keep : Pqxdh.Bytes → K) (query : ReceiveSpec.Domain) (history : List Pqxdh.Bytes) :
    erasedNextPublic (eraseQuery keep query) history = AdaptiveCtxSharedTarget.nextPublic query history := by
  rcases query with ((coin | (hash | input)) | raw) <;> rfl

/-- Literal interpretation of the original dynamic known-key reduction under random replay. -/
noncomputable def randomReduction (decode : RawDecoder) (crypto : Pqxdh.Crypto) :
    QueryImpl AdaptiveCtxDynamicKnownKeys.Spec
      (StateT (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) ProbComp) :=
  ((PqxdhRecordLiftCtxRandom.randomReplayImpl decode).mapStateTBase
    (AdaptiveCtxDynamicKnownKeys.reductionImpl crypto)).flattenStateT

/-- Real known-key code remains original; only its forwarded coin/hash interpretation changes. -/
noncomputable def erasedReduction {K : Type} (keep : Pqxdh.Bytes → K) (decode : RawDecoder) (crypto : Pqxdh.Crypto) :
    QueryImpl (ErasedDynamicSpec K) (StateT (ReductionView K) ProbComp) := fun query before =>
  match query with
  | .inl selected => do
      let result ← erasedImpl keep decode selected before.2
      pure (result.1, ({ before.1 with selectedPublic := erasedNextPublic selected before.1.selectedPublic }, result.2))
  | .inr known => do
      let result ← (simulateQ (erasedHashImpl keep decode)
        ((AdaptiveCtxSharedModes.localImpl true known.decode crypto known.key known.request).run
          (before.1.others known.slot))).run before.2
      pure (result.1.1, ({ before.1 with others := Function.update before.1.others known.slot result.1.2 }, result.2))

/-- The actual dynamic query retains its reply together with the full known and selected reached states. -/
theorem random_reduction_query_view {K : Type} (keep : Pqxdh.Bytes → K)
    {direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction} {position : Nat}
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (eraseDynamicReply keep query) (Prod.map id (receiveView keep)) <$>
        randomReduction decode crypto query before =
      erasedReduction keep decode crypto (eraseDynamicQuery keep query) (before.1, receiveView keep before.2) := by
  have map_apply {A B : Type} (f : A → B) (action : StateT ReceiveState ProbComp A) (state : ReceiveState) :
      (f <$> action) state = (fun result => (f result.1, result.2)) <$> action state :=
    StateT.run_map f action state
  cases query with
  | inl selected =>
    have step := random_query_view keep fits decode selected before.2
    have mapped := congrArg (Functor.map (fun result =>
      (result.1, ({ before.1 with selectedPublic := AdaptiveCtxSharedTarget.nextPublic selected before.1.selectedPublic }, result.2)))) step
    simpa [randomReduction, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, AdaptiveCtxDynamicKnownKeys.reductionImpl,
      erasedReduction, eraseDynamicQuery, eraseDynamicReply, erasedNextPublic_erase,
      StateT.run, StateT.mk, map_apply, bind_pure_comp, Functor.map_map] using mapped
  | inr known =>
    have step := forwarded_program_view keep decode
      ((AdaptiveCtxSharedModes.localImpl true known.decode crypto known.key known.request).run
        (before.1.others known.slot)) before.2
    rw [QueryImpl.simulateQ_compose] at step
    have mapped := congrArg (Functor.map (fun result =>
      (result.1.1, ({ before.1 with others := Function.update before.1.others known.slot result.1.2 }, result.2)))) step
    simpa [randomReduction, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, AdaptiveCtxDynamicKnownKeys.reductionImpl,
      erasedReduction, eraseDynamicQuery, eraseDynamicReply, StateT.run, StateT.mk, map_apply, bind_pure_comp, Functor.map_map] using mapped

/-- The selected-source seal class depends on the actual constructor alone. -/
def sealFlag (query : ReceiveSpec.Domain) : Bool :=
  match query with
  | .inl (.inr (.inr _)) => true
  | _ => false

/-- These are precisely the selected-seal and known-key-seal query classes. -/
def sealClasses : AdaptiveCtxDynamicKnownKeys.Spec.Domain → Bool × Bool
  | .inl selected => (sealFlag selected, false)
  | .inr known => (false, sealFlag known.request)

/-- The same constructor classes remain available after selected input erasure. -/
def erasedSealFlag {K : Type} (query : (ErasedSpec K).Domain) : Bool :=
  match query with
  | .inl (.inr (.inr _)) => true
  | _ => false

/-- The known request remains verbatim when identifying its seal class. -/
def erasedSealClasses {K : Type} : (ErasedDynamicSpec K).Domain → Bool × Bool
  | .inl selected => (erasedSealFlag selected, false)
  | .inr known => (false, sealFlag known.request)

/-- Input projection preserves both actual stamp classes. -/
theorem sealClasses_erase {K : Type} (keep : Pqxdh.Bytes → K) (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) :
    erasedSealClasses (eraseDynamicQuery keep query) = sealClasses query := by
  rcases query with (((coin | (hash | input)) | raw) | known) <;> rfl

/-- The first class is the original selected SourceSeal predicate. -/
theorem selected_class_exact (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) :
    (sealClasses query).1 = true ↔ AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxQueryBounds.SourceSeal query := by
  rcases query with (((coin | (hash | input)) | raw) | known) <;>
    simp [sealClasses, sealFlag, AdaptiveCtxDynamicKnownBounds.TargetClass, AdaptiveCtxQueryBounds.SourceSeal]

/-- The second class is SourceSeal on the original known call's request. -/
theorem known_class_exact (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) :
    (sealClasses query).2 = true ↔
      (match query with | .inl _ => False | .inr known => AdaptiveCtxQueryBounds.SourceSeal known.request) := by
  rcases query with (selected | known)
  · simp [sealClasses]
  · rcases known with ⟨slot, key, decode, ((coin | (hash | input)) | raw)⟩ <;>
      simp [sealClasses, sealFlag, AdaptiveCtxQueryBounds.SourceSeal]

/-- The approved stamp condition permits dependence only on those two query classes. -/
def ClassDependent {C : Type} (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) : Prop :=
  ∀ left right, sealClasses left = sealClasses right → ∀ counter, stamp left counter = stamp right counter

/-- Canonical stamping uses only the two erased query classes, retaining the counter itself. -/
noncomputable def classStamp {C : Type} (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C)
    (classes : Bool × Bool) (counter : C) : C :=
  @dite C (∃ query, sealClasses query = classes) (Classical.propDecidable _)
    (fun found => stamp (Classical.choose found) counter) (fun _ => counter)

/-- Every approved original stamp is exactly its canonical class-only form. -/
theorem classStamp_actual {C : Type} (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C)
    (respects : ClassDependent stamp) (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (counter : C) :
    classStamp stamp (sealClasses query) counter = stamp query counter := by
  have found : ∃ other, sealClasses other = sealClasses query := ⟨query, rfl⟩
  simpa only [classStamp, dite_eq_left found] using
    respects _ query (Classical.choose_spec found) counter

/-- Actual dynamic calls carry their class-dependent stamp without erasing any counter value. -/
noncomputable def stampedReduction {C : Type} (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) :
    QueryImpl AdaptiveCtxDynamicKnownKeys.Spec
      (StateT (C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) ProbComp) := fun query before => do
  let result ← randomReduction decode crypto query before.2
  pure (result.1, (stamp query before.1, result.2))

/-- The canonical stamped handler uses erased input, both classes and the same entering counter. -/
noncomputable def erasedStampedReduction {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (decode : RawDecoder) (crypto : Pqxdh.Crypto) :
    QueryImpl (ErasedDynamicSpec K) (StateT (C × ReductionView K) ProbComp) := fun query before => do
  let result ← erasedReduction keep decode crypto query before.2
  pure (result.1, (classStamp stamp (erasedSealClasses query) before.1, result.2))

/-- The counter-stamped original dynamic query has one exact joint erased reply/state law. -/
theorem random_stamped_query_view {K C : Type} (keep : Pqxdh.Bytes → K)
    {direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction} {position : Nat}
    (fits : Fits keep direction position) (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C)
    (respects : ClassDependent stamp) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (before : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (eraseDynamicReply keep query) (Prod.map id (Prod.map id (receiveView keep))) <$>
        stampedReduction stamp decode crypto query before =
      erasedStampedReduction keep stamp decode crypto (eraseDynamicQuery keep query)
        (before.1, before.2.1, receiveView keep before.2.2) := by
  have step := random_reduction_query_view keep fits decode crypto query before.2
  have mapped := congrArg (Functor.map (fun result => (result.1, (stamp query before.1, result.2)))) step
  simpa [stampedReduction, erasedStampedReduction, sealClasses_erase, classStamp_actual stamp respects,
    bind_pure_comp, Functor.map_map] using mapped

#guard_full_output_values randomReduction includes [AdaptiveCtxDynamicKnownKeys.reductionImpl, PqxdhRecordLiftCtxRandom.randomReplayImpl]
#guard_full_output_values erasedReduction includes [AdaptiveCtxSharedModes.localImpl, erasedImpl, erasedHashImpl]
#guard_full_output_values stampedReduction includes [randomReduction]
#guard_full_output_values erasedStampedReduction includes [erasedReduction, classStamp]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedHashImpl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedHashImpl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.forwarded_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.forwarded_query_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.forwarded_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.forwarded_program_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ReductionView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ReductionView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ErasedDynamicSpec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ErasedDynamicSpec
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.eraseDynamicQuery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.eraseDynamicQuery
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.eraseDynamicReply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.eraseDynamicReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedNextPublic' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedNextPublic
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedNextPublic_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedNextPublic_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.randomReduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.randomReduction
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedReduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedReduction
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_reduction_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_reduction_query_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sealFlag' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sealFlag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sealClasses' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sealClasses
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSealFlag' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSealFlag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSealClasses' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSealClasses
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sealClasses_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sealClasses_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.selected_class_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.selected_class_exact
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_class_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.known_class_exact
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ClassDependent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ClassDependent
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.classStamp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.classStamp
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.classStamp_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.classStamp_actual
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stampedReduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stampedReduction
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedStampedReduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedStampedReduction
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_stamped_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_stamped_query_view
