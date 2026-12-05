-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureServerKernel
/-! Actual Server Accept retention and side callbacks preserve their real current masks, frontend transition, parsed tick, authentication, reservation and ordered observations over the same reached local Word state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement PqxdhRecordLiftInterface PqxdhKemIndCca CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

/-- The actual frontend transition keeps its original uncounted draws and commits the returned frontend over the same reached state. -/
noncomputable def erasedServerFrontendP
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State ProbComp A) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) A := fun before =>
  let started := maskViewedSlot (source := source) before
  (fun actual => (actual.1, finishViewedBuildFrontend (source := source) actual.2 started)) <$>
    simulateQ ctxQueries (simulateQ Known.coin (work.run (frontendPart started.1.1.1)))

/-- This actual frontend wrapper retains the full original transition/reply and both current masks without a frame promise. -/
theorem server_frontend_p_view (direction : Direction) (position : Nat)
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State ProbComp A)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (frontendWork (fun frontend => StateT.lift (simulateQ ctxQueries (simulateQ Known.coin (work.run frontend))))).run before =
      (erasedServerFrontendP (source := source) work).run (slotView direction position before) := by
  rw [frontend_work_run]
  simp only [erasedServerFrontendP, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map]
  rfl

/-- Actual replay-aware one-use retention supplies its frontend transition internally. -/
theorem server_retain_view (direction : Direction) (position : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (ServerAccept.retain ready).run before =
      (erasedServerFrontendP (source := source)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready)).run (slotView direction position before) :=
  server_frontend_p_view direction position _ before

/-- Original frontend transitions forward only their own original ambient draws. -/
theorem server_frontend_p_queries
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State ProbComp A)
    (before : SlotViewType n source P KemSK) :
    ((erasedServerFrontendP (source := source) work).run before).AllQueriesSatisfy RetainedServiceQuery := by
  simpa only [erasedServerFrontendP, StateT.run, finish_queries_map_iff] using
    finish_coin_queries (work.run (frontendPart (maskViewedSlot (source := source) before).1.1.1))

/-- Ordinary observed callbacks keep the entering ordered list beside the same actual reply and reached local view. -/
noncomputable def erasedServerObserve
    (work : StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) A) :
    StateT (ObservedViewType n source P KemSK) (OracleComp ServiceSpec) A := fun before =>
  (fun actual => (actual.1, (before.1, actual.2))) <$> work.run before.2

/-- Literal side callbacks keep the same current pin/control/consumed values and actual parsed counter increment. -/
noncomputable def erasedServerSide (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
      (StateT (ObservedViewType n source P KemSK) (OracleComp ServiceSpec))
  | .view => fun before =>
      let current := maskViewedSlot (source := source) before.2
      pure (⟨current.1.1.1.control, current.1.1.1.consumed⟩, (before.1, current))
  | .tick => fun before =>
      let current := maskViewedSlot (source := source) before.2
      let native : NativeViewType n source P := (current.1.1.1, current.1.1.2.1, current.1.1.2.2.1 + 1,
        current.1.1.2.2.2.1, current.1.1.2.2.2.2)
      pure ((), (before.1, maskViewedSlot (source := source) (commitViewedNative (source := source) native current)))
  | .pin => fun before =>
      let current := maskViewedSlot (source := source) before.2
      pure (.ok (.Some current.1.1.1.pin), (before.1, current))
  | .authenticate pin packet => erasedServerObserve (erasedServerAuthentication (source := source) crypto verify pin packet)
  | .reserve => erasedServerObserve (erasedPlatformWork (source := source) reserveRegistration)

/-- All actual side callbacks retain the same reply, full ordered observations and reached local state with no caller certificate. -/
theorem server_side_view (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (reserveRegistration : StateT P ProbComp Bool) (direction : Direction) (position : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : ObservedSlotState n source P KemSK) :
    Prod.map id (observedSlotView direction position) <$>
      (ServerAccept.side setup reserveRegistration query).run before =
      (erasedServerSide (source := source) setup.source.crypto source.verify reserveRegistration query).run
        (observedSlotView direction position before) := by
  have lifted {B : Type} (original : ServiceM n source P KemSK B)
      (erased : StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) B)
      (same : Prod.map id (slotView direction position) <$> original.run before.2 =
        erased.run (slotView direction position before.2)) :
      Prod.map id (observedSlotView direction position) <$> (Commands.liftObserved original).run before =
        (erasedServerObserve erased).run (observedSlotView direction position before) := by
    have actual := congrArg (Functor.map (fun actual => (actual.1, (before.1, actual.2)))) same
    rw [Commands.lift_observed_run]
    simpa only [erasedServerObserve, StateT.run, observedSlotView,
      Functor.map_map, Prod.map, id_eq] using actual
  cases query with
  | view =>
    change Prod.map id (observedSlotView direction position) <$>
      (Commands.liftObserved (do
        let current ← getNative
        pure (⟨current.server.control, current.server.consumed⟩ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.View))).run before = _
    rw [Commands.lift_observed_run]
    simp only [StateT.run_bind, get_native_run, pure_bind, erasedServerSide]
    rfl
  | tick =>
    change Prod.map id (observedSlotView direction position) <$>
      (Commands.liftObserved (do
        let current ← getNative
        putNative {current with parsedAccepts := current.parsedAccepts + 1})).run before = _
    rw [Commands.lift_observed_run]
    simp only [StateT.run_bind, get_native_run, pure_bind, put_native_run, map_pure, erasedServerSide]
    rfl
  | pin =>
    change Prod.map id (observedSlotView direction position) <$>
      (Commands.liftObserved (do
        let current ← getNative
        pure (.ok (.Some current.server.pin) : RustM (core.option.Option session.ServerAuthenticationPin)))).run before = _
    rw [Commands.lift_observed_run]
    simp only [StateT.run_bind, get_native_run, pure_bind, erasedServerSide]
    rfl
  | authenticate pin packet => exact lifted _ _ (server_authentication_view direction position setup.source.crypto source.verify pin packet before.2)
  | reserve => exact lifted _ _ (platform_work_view direction position reserveRegistration before.2)

/-- Every actual side case supplies the retained-query restriction internally, including the full authentication syntax. -/
theorem server_side_queries (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (reserveRegistration : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : ObservedViewType n source P KemSK) :
    ((erasedServerSide (source := source) crypto verify reserveRegistration query).run before).AllQueriesSatisfy RetainedServiceQuery := by
  have lifted {B : Type}
      (work : StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) B)
      (safe : (work.run before.2).AllQueriesSatisfy RetainedServiceQuery) :
      ((erasedServerObserve work).run before).AllQueriesSatisfy RetainedServiceQuery :=
    (finish_queries_map_iff RetainedServiceQuery (fun actual : B × SlotViewType n source P KemSK => (actual.1, (before.1, actual.2))) (work.run before.2)).mpr safe
  cases query with
  | view | tick | pin => exact allQueriesSatisfy_pure _ _
  | authenticate pin packet =>
    change ((fun actual : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) ×
        SlotViewType n source P KemSK => (actual.1, (before.1, actual.2))) <$>
      (erasedServerAuthentication (n := n) (source := source) (P := P) (KemSK := KemSK)
        crypto verify pin packet).run before.2).AllQueriesSatisfy RetainedServiceQuery
    rw [finish_queries_map_iff]
    change ((fun actual : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) ×
        SlotViewType n source P KemSK => (actual.1, maskViewedSlot (source := source) actual.2)) <$>
      ((simulateQ (erasedServerAuthenticationCalls (source := source) crypto verify)
        (RegistrationAuthenticationExecutor.begin pin packet)).run before.2)).AllQueriesSatisfy RetainedServiceQuery
    generalize RegistrationAuthenticationExecutor.begin pin packet = work
    rw [finish_queries_map_iff]
    apply finish_queries_state
    intro query current
    cases query with
    | hash request =>
      simp only [erasedServerAuthenticationCalls, bind_pure_comp, StateT.run_map, finish_queries_map_iff]
      simp only [erasedResponseHash, erasedPrimitiveWork, hashPrimitive, StateT.run,
        bind_pure_comp, finish_queries_map_iff, Known.hash, ctxQueries,
        simulateQ_spec_query, allQueriesSatisfy_query_iff, RetainedServiceQuery, RetainedKnownQuery]
    | mldsa request | ed25519 request => exact allQueriesSatisfy_pure _ _
  | reserve => exact lifted _ (bundle_platform_queries reserveRegistration before.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerFrontendP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerFrontendP
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_frontend_p_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_frontend_p_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_retain_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_retain_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_frontend_p_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_frontend_p_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerObserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerObserve
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerSide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerSide
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_side_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_side_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_side_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_side_queries

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_retain_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_frontend_p_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_side_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_authentication_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.platform_work_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_frontend_p_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontend_work_run]
