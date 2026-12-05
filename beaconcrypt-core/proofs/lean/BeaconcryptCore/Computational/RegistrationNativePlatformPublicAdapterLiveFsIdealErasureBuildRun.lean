-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureBuildFrontend
/-! Complete original Build keeps the actual frontend refusal, fresh reached-state rejoin and current-only masks. Its original callback syntax supplies the retained-query restriction internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The actual returned frontend commits over the SAME reached server/world, with both original masks. -/
def finishBuildFrontend (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) : State n source P KemSK :=
  let current := maskNative before.1.1
  let committed := {current with server := withFrontend current.server frontend}
  ((maskNative committed, before.1.2), before.2)

/-- The kept rejoin updates only the actual frontend fields over the retained reached server. -/
def finishViewedBuildFrontend (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  let current := maskViewedSlot (source := source) before
  let native := replaceViewedServer (source := source) (withFrontend current.1.1.1 frontend) current.1.1
  maskViewedSlot (source := source) ((native, current.1.2), current.2)

/-- Rejoin changes no physical owner coordinate and retains each saved snapshot on its own table. -/
theorem build_rejoin_view (direction : Direction) (position : Nat)
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (before : State n source P KemSK) :
    slotView direction position (finishBuildFrontend frontend before) =
      finishViewedBuildFrontend (source := source) frontend (slotView direction position before) := rfl

variable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Execute the complete original one-use frontend at its masked entering view, then commit over its actual reached state. -/
noncomputable def erasedBuild (handle : Nat) (application : Option (Slice U8)) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)
      (Option (RustM (Option (U64 × alloc.vec.Vec U8)))) := fun before =>
  let started := maskViewedSlot (source := source) before
  (fun actual => (actual.1.1, finishViewedBuildFrontend (source := source) actual.1.2 actual.2)) <$>
    (erasedBuildFrontend kdf decode allocation credential reservePeer helper writer handle application
      (frontendPart started.1.1.1)).run started

/-- Entire original Build preserves its joint original reply and full reached local view through fresh rejoin. -/
theorem build_view (direction : Direction) (position : Nat)
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (Build.build kdf decode allocation credential reservePeer helper writer handle application).run before =
      (erasedBuild (source := source) kdf decode allocation credential reservePeer helper writer handle application).run
        (slotView direction position before) := by
  rw [Build.build_run]
  have actual := build_frontend_view direction position kdf decode allocation credential reservePeer helper writer
    handle application (frontendPart (maskNative before.1.1).server) (maskCurrentSlotState before)
  have mapped := congrArg (Functor.map (fun actual =>
    (actual.1.1, finishViewedBuildFrontend (source := source) actual.1.2 actual.2))) actual
  simp only [erasedBuild, StateT.run, bind_pure_comp, Functor.map_map,
    Prod.map, id_eq, slotView_mask_current] at mapped ⊢
  convert mapped using 1 <;> rfl

/-- Every actual frontend callback supplies its retained-query restriction at each real refusal/state coordinate. -/
theorem erased_build_frontend_query_safe (query : BuildFrontendSpec.Domain) (seen : Bool)
    (before : SlotViewType n source P KemSK) :
    (((erasedBuildFrontendQueries (source := source) kdf decode allocation credential reservePeer helper writer query).run seen).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  have lifted {A : Type} (work : StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) A)
      (safe : (work.run before).AllQueriesSatisfy RetainedServiceQuery) :
      (((StateT.lift work : StateT Bool (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)) A).run seen).run before).AllQueriesSatisfy
        RetainedServiceQuery := by
    simpa only [Aux.nested_lift_run, finish_queries_map_iff] using safe
  cases query with
  | inl request =>
    apply lifted
    simpa only [erasedBuildAdHash, bind_pure_comp, StateT.run_map, finish_queries_map_iff,
      erasedPublicationQueries, erasedSigning] using
      publication_callback_queries credential writer (.inl (.hash request)) before
  | inr query => cases query with
    | inl ignored => exact lifted _ (bundle_platform_queries reservePeer before)
    | inr query => cases query with
      | inl keyId => exact lifted _ (allQueriesSatisfy_pure _ _)
      | inr value =>
        rcases value with ⟨control, reference, initial⟩
        have map_apply {A B : Type} (f : A → B)
            (work : StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) A)
            (state : SlotViewType n source P KemSK) :
            (f <$> work) state = (fun actual => (f actual.1, actual.2)) <$> work state := by
          change (f <$> work).run state = _
          rw [StateT.run_map]
          rfl
        simpa only [erasedBuildFrontendQueries, StateT.run, map_apply, finish_queries_map_iff] using
          erased_build_service_queries kdf decode allocation
            (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference initial before

/-- The real nested refusal/state interpreter supplies the target restriction throughout adaptive frontend syntax. -/
theorem build_frontend_program_safe {A S : Type}
    (implementation : QueryImpl BuildFrontendSpec (StateT Bool (StateT S (OracleComp ServiceSpec))))
    (leaf : ∀ query seen before, (((implementation query).run seen).run before).AllQueriesSatisfy RetainedServiceQuery)
    (work : OracleComp BuildFrontendSpec A) (seen : Bool) (before : S) :
    (((simulateQ implementation work).run seen).run before).AllQueriesSatisfy RetainedServiceQuery := by
  induction work using OracleComp.inductionOn generalizing seen before with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact allQueriesSatisfy_bind (leaf query seen before) (fun actual => ih actual.1.1 actual.1.2 actual.2)

/-- The complete original frontend, including refusal projection, has no selected raw-opening query. -/
theorem erased_build_frontend_safe (handle : Nat) (application : Option (Slice U8))
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (before : SlotViewType n source P KemSK) :
    ((erasedBuildFrontend (source := source) kdf decode allocation credential reservePeer helper writer
      handle application frontend).run before).AllQueriesSatisfy RetainedServiceQuery := by
  simpa only [erasedBuildFrontend, StateT.run_map, finish_queries_map_iff] using
    build_frontend_program_safe
      (erasedBuildFrontendQueries (source := source) kdf decode allocation credential reservePeer helper writer)
      (erased_build_frontend_query_safe kdf decode allocation credential reservePeer helper writer)
      (buildFrontendWork handle application frontend) false before

/-- Original fresh rejoin and masks are query-free and retain the internally proved frontend restriction. -/
theorem erased_build_queries (handle : Nat) (application : Option (Slice U8))
    (before : SlotViewType n source P KemSK) :
    ((erasedBuild (source := source) kdf decode allocation credential reservePeer helper writer handle application).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  simpa only [erasedBuild, StateT.run, finish_queries_map_iff] using
    erased_build_frontend_safe kdf decode allocation credential reservePeer helper writer handle application _ _

/-- The complete actual Build supplies its compiler restriction internally, without a caller execution certificate. -/
theorem build_queries (direction : Direction) (position : Nat) (handle : Nat)
    (application : Option (Slice U8)) (before : State n source P KemSK) :
    ((Build.build kdf decode allocation credential reservePeer helper writer handle application).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  apply (finish_queries_map_iff RetainedServiceQuery (Prod.map id (slotView direction position)) _).mp
  rw [build_view]
  exact erased_build_queries kdf decode allocation credential reservePeer helper writer handle application _

/-- The complete original Build crosses the random compiler with the SAME original reply/reached state and replay coordinates. -/
theorem build_compiled {K : Type} (keep : Pqxdh.Bytes → K)
    (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Build.build kdf decode allocation credential reservePeer helper writer handle application).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedBuild (source := source) kdf decode allocation credential reservePeer helper writer handle application).run
          (slotView direction position before))))).run (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto kdf world stop _ _ _
    (build_view kdf decode allocation credential reservePeer helper writer direction position handle application before)
    (build_queries kdf decode allocation credential reservePeer helper writer direction position handle application before) (next, replay)

/-- The SAME complete Build retains approved per-query stamps, allocation and replay states jointly. -/
theorem build_compiled_stamped {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Build.build kdf decode allocation credential reservePeer helper writer handle application).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedBuild (source := source) kdf decode allocation credential reservePeer helper writer handle application).run
          (slotView direction position before))))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop _ _ _
    (build_view kdf decode allocation credential reservePeer helper writer direction position handle application before)
    (build_queries kdf decode allocation credential reservePeer helper writer direction position handle application before) (next, replay)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishBuildFrontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishBuildFrontend
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishViewedBuildFrontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishViewedBuildFrontend
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_rejoin_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_rejoin_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBuild
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_build_frontend_query_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_build_frontend_query_safe
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_frontend_program_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_frontend_program_safe
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_build_frontend_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_build_frontend_safe
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_build_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_build_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.build_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_frontend_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_queries]
