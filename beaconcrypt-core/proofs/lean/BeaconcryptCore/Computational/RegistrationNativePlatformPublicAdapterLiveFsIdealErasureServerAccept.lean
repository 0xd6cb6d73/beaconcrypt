-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureServerSide
/-! Complete original typed Accept threads its original tick/replay/reservation/agreement/retention syntax, root observations and actual reached local state. Every callback map and compiler restriction is supplied internally. -/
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
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (reserveRegistration : StateT P ProbComp Bool)

/-- The actual observed driver keeps the root journal/memoizer and ordinary primitive AST in their original order. -/
noncomputable def erasedServerDriver (rootIndex : Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (StateT (ObservedViewType n source P KemSK) (OracleComp ServiceSpec))
  | .inl query => do
      erasedServerObserve (erasedServerJournal (.root (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1)))
      erasedFinishRootProgram setup.hmac rootIndex query
  | .inr query => erasedServerObserve
      (erasedServerOld setup checks representation seed selected pairs publicKey challenge exposed query)

/-- Every actual root/ordinary driver reply and ordered observation remains jointly tied to its SAME full reached view. -/
theorem server_driver_view (direction : Direction) (position : Nat) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : ObservedSlotState n source P KemSK) :
    Prod.map id (observedSlotView direction position) <$>
      (ServerAccept.driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex query).run before =
      (erasedServerDriver (source := source) setup checks representation seed selected pairs publicKey challenge exposed rootIndex query).run
        (observedSlotView direction position before) := by
  have lifted {B : Type} (original : ServiceM n source P KemSK B)
      (erased : StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) B)
      (same : Prod.map id (slotView direction position) <$> original.run before.2 =
        erased.run (slotView direction position before.2)) :
      Prod.map id (observedSlotView direction position) <$> (Commands.liftObserved original).run before =
        (erasedServerObserve erased).run (observedSlotView direction position before) := by
    have actual := congrArg (Functor.map (fun actual => (actual.1, (before.1, actual.2)))) same
    rw [Commands.lift_observed_run]
    simpa only [erasedServerObserve, StateT.run, observedSlotView, Functor.map_map, Prod.map, id_eq] using actual
  cases query with
  | inl query =>
    change Prod.map id (observedSlotView direction position) <$>
      ((Commands.liftObserved (ServerAccept.journal (.root (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1)))) >>= fun _ =>
        rootProgram setup.hmac rootIndex query).run before = _
    have journal := lifted _ _ (server_journal_view direction position
      (.root (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1)) before.2)
    simp only [erasedServerDriver, StateT.run_bind, map_bind]
    rw [← journal]
    simp only [bind_map_left]
    apply bind_congr
    intro actual
    exact finish_root_program_view direction position setup.hmac rootIndex query actual.2
  | inr query =>
    exact lifted _ _ (server_old_view setup checks representation seed selected pairs publicKey challenge exposed direction position query before.2)

/-- Both actual observed driver branches derive their retained-query facts internally. -/
theorem server_driver_queries (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : ObservedViewType n source P KemSK) :
    ((erasedServerDriver (source := source) setup checks representation seed selected pairs publicKey challenge exposed rootIndex query).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  cases query with
  | inl query =>
    simp only [erasedServerDriver, StateT.run_bind]
    apply allQueriesSatisfy_bind
    · exact allQueriesSatisfy_pure _ _
    · intro actual; exact finish_erased_root_queries setup.hmac rootIndex query actual.2
  | inr query =>
    change ((fun actual : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query ×
      SlotViewType n source P KemSK => (actual.1, (before.1, actual.2))) <$>
      (erasedServerOld (source := source) setup checks representation seed selected pairs publicKey challenge exposed query).run before.2).AllQueriesSatisfy _
    rw [finish_queries_map_iff]
    exact server_old_queries setup checks representation seed selected pairs publicKey challenge exposed query before.2

/-- Literal Current dispatch keeps the same actual driver, one-use retained transition and side effects. -/
noncomputable def erasedAcceptHandler (rootIndex : Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec
      (StateT (ObservedViewType n source P KemSK) (OracleComp ServiceSpec))
  | .inl (.inl query) => erasedServerDriver setup checks representation seed selected pairs publicKey challenge exposed rootIndex query
  | .inl (.inr ready) => erasedServerObserve (erasedServerFrontendP
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready))
  | .inr query => erasedServerSide setup.source.crypto source.verify reserveRegistration query

/-- Every actual Current callback has the full original reply/observations/reached-state law, without an incoming source invariant. -/
theorem accept_handler_view (direction : Direction) (position : Nat) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : ObservedSlotState n source P KemSK) :
    Prod.map id (observedSlotView direction position) <$>
      (ServerAccept.acceptHandler setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex query).run before =
      (erasedAcceptHandler (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex query).run
        (observedSlotView direction position before) := by
  rcases query with (query | ready) | query
  · exact server_driver_view setup checks representation seed selected pairs publicKey challenge exposed direction position rootIndex query before
  · have actual := congrArg (Functor.map (fun actual => (actual.1, (before.1, actual.2))))
      (server_retain_view direction position ready before.2)
    change Prod.map id (observedSlotView direction position) <$>
      (Commands.liftObserved (ServerAccept.retain ready)).run before = _
    rw [Commands.lift_observed_run]
    simp only [erasedAcceptHandler, erasedServerObserve, StateT.run,
      Functor.map_map, Prod.map, observedSlotView, id_eq] at actual ⊢
    convert actual using 1; rfl
  · exact server_side_view setup reserveRegistration direction position query before

/-- The actual three Current callback families supply their query restriction without a final caller predicate. -/
theorem accept_handler_queries (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : ObservedViewType n source P KemSK) :
    ((erasedAcceptHandler (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex query).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  rcases query with (query | ready) | query
  · exact server_driver_queries setup checks representation seed selected pairs publicKey challenge exposed rootIndex query before
  · change ((fun actual : RustM (Option Nat) × SlotViewType n source P KemSK =>
      (actual.1, (before.1, actual.2))) <$>
      (erasedServerFrontendP (source := source)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready)).run before.2).AllQueriesSatisfy _
    rw [finish_queries_map_iff]
    exact server_frontend_p_queries _ _
  · exact server_side_queries setup.source.crypto source.verify reserveRegistration query before

/-- Run the complete original typed Accept AST once, preserving all tick/replay/reservation/retention branches. -/
noncomputable def erasedObservedAccept (rootIndex : Nat) (packet : registration.InitPacket) :
    StateT (ObservedViewType n source P KemSK) (OracleComp ServiceSpec) (RustM (Option Nat)) :=
  simulateQ (erasedAcceptHandler setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)

/-- Entire original observed Accept preserves its SAME reply, complete ordered observations and full reached local view. -/
theorem observed_accept_view (direction : Direction) (position : Nat) (rootIndex : Nat)
    (packet : registration.InitPacket) (before : ObservedSlotState n source P KemSK) :
    Prod.map id (observedSlotView direction position) <$>
      (ServerAccept.observed setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex packet).run before =
      (erasedObservedAccept (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex packet).run
        (observedSlotView direction position before) :=
  finish_state_program_view _ _ _
    (accept_handler_view setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration direction position rootIndex) _ before

/-- The complete original typed Accept supplies every compiler restriction internally from its actual Current callbacks. -/
theorem erased_observed_accept_queries (rootIndex : Nat) (packet : registration.InitPacket)
    (before : ObservedViewType n source P KemSK) :
    ((erasedObservedAccept (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex packet).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  change ((simulateQ (erasedAcceptHandler (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run before).AllQueriesSatisfy _
  generalize RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet = work
  exact finish_queries_state RetainedServiceQuery _
    (accept_handler_queries setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex) work before

/-- The whole actual observed Accept needs no caller query, body or source-prefix certificate. -/
theorem observed_accept_queries (direction : Direction) (position : Nat) (rootIndex : Nat)
    (packet : registration.InitPacket) (before : ObservedSlotState n source P KemSK) :
    ((ServerAccept.observed setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex packet).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  change ((simulateQ (ServerAccept.acceptHandler setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run before).AllQueriesSatisfy _
  generalize RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet = work
  apply (finish_queries_map_iff RetainedServiceQuery (Prod.map id (observedSlotView direction position)) _).mp
  rw [finish_state_program_view (observedSlotView direction position) _ _
    (accept_handler_view setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration direction position rootIndex)]
  exact finish_queries_state RetainedServiceQuery _
    (accept_handler_queries setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex) work _

/-- Complete original observed Accept crosses the random compiler with its SAME reply, observations, full state and replay coordinates. -/
theorem observed_accept_compiled {K : Type} (keep : Pqxdh.Bytes → K)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (rootIndex : Nat) (packet : registration.InitPacket) (before : ObservedSlotState n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (observedSlotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((ServerAccept.observed setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex packet).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedObservedAccept (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex packet).run
          (observedSlotView direction position before))))).run (next, replay.1, receiveView keep replay.2) := by
  unfold ServerAccept.observed erasedObservedAccept
  generalize RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet = work
  have same := finish_state_program_view (observedSlotView direction position)
    (ServerAccept.acceptHandler setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex)
    (erasedAcceptHandler (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex)
    (accept_handler_view setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration direction position rootIndex) work before
  have safe : ((simulateQ (ServerAccept.acceptHandler setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex) work).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
    apply (finish_queries_map_iff RetainedServiceQuery (Prod.map id (observedSlotView direction position)) _).mp
    rw [same]
    exact finish_queries_state RetainedServiceQuery _
      (accept_handler_queries setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex) work _
  exact finish_prefix_compiled keep fits decode crypto kdf world stop _ _ _ same safe (next, replay)

/-- The SAME entire observed Accept retains approved per-query stamps and every actual allocation/replay coordinate jointly. -/
theorem observed_accept_compiled_stamped {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (rootIndex : Nat) (packet : registration.InitPacket) (before : ObservedSlotState n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (observedSlotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((ServerAccept.observed setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex packet).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedObservedAccept (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex packet).run
          (observedSlotView direction position before))))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  unfold ServerAccept.observed erasedObservedAccept
  generalize RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet = work
  have same := finish_state_program_view (observedSlotView direction position)
    (ServerAccept.acceptHandler setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex)
    (erasedAcceptHandler (source := source) setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex)
    (accept_handler_view setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration direction position rootIndex) work before
  have safe : ((simulateQ (ServerAccept.acceptHandler setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex) work).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
    apply (finish_queries_map_iff RetainedServiceQuery (Prod.map id (observedSlotView direction position)) _).mp
    rw [same]
    exact finish_queries_state RetainedServiceQuery _
      (accept_handler_queries setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration rootIndex) work _
  exact finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop _ _ _ same safe (next, replay)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerDriver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerDriver
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_driver_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_driver_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_driver_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_driver_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAcceptHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAcceptHandler
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.accept_handler_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.accept_handler_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.accept_handler_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.accept_handler_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedObservedAccept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedObservedAccept
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observed_accept_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observed_accept_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_observed_accept_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_observed_accept_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observed_accept_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observed_accept_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observed_accept_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observed_accept_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observed_accept_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observed_accept_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observed_accept_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.accept_handler_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_state_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observed_accept_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.accept_handler_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.accept_handler_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prefix_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observed_accept_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.accept_handler_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.accept_handler_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_prefix_compiled_stamped]
