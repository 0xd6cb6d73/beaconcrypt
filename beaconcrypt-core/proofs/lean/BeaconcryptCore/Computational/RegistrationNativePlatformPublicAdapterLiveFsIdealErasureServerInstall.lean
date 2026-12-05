-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasurePublication
/-! Original Server insertion keeps its real charge, vacancy guards and exact reached peer table. Current owner classifications are preserved internally; saved snapshots keep their own tables. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual Server attempt never changes the physical owner table, including either charged rejection. -/
theorem server_install_owners (keyId : U64) (binding : PeerBinding) (kernel : Kernel) (before : RecordState n) :
    (installServerKernel keyId binding kernel before).2.owners = before.owners := by
  simp only [installServerKernel, chargeKind]
  split
  · rfl
  · split <;> rfl

/-- Commit the actual reached record World at its retained raw-server coordinate. -/
def replaceViewedRecord (record : RecordState n) (before : SlotViewType n source P KemSK) :
    SlotViewType n source P KemSK :=
  let server := before.1.1.1
  let marked := { server with world := { server.world with world := record } }
  ((replaceViewedServer (source := source) marked before.1.1, before.1.2), before.2)

/-- Current classification is unchanged when the exact actual physical owner table is preserved. -/
theorem record_replaced_view (direction : Direction) (position : Nat) (record : RecordState n)
    (before : State n source P KemSK) (owners : record.owners = before.1.1.server.world.world.owners) :
    slotView direction position (replaceRecord record before) =
      replaceViewedRecord (source := source) record (slotView direction position before) := by
  have mapped := nativeView_server_update direction position before.1.1
    {before.1.1.server with world := {before.1.1.server.world with world := record}} owners
  simpa only [slotView, wordView, nativeView, replaceRecord, replaceViewedRecord] using
    congrArg (fun current : NativeViewType n source P =>
      ((current, before.1.2.1, before.1.2.2.map (wordReadView direction position)), before.2)) mapped

/-- Run the SAME original pure Server insertion over its full retained record World. -/
noncomputable def erasedServerInstallWord (keyId : U64) (binding : PeerBinding) (kernel : Kernel) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) Bool := fun before =>
  let obtained := installServerKernel keyId binding kernel before.1.1.1.world.world
  pure (obtained.1, replaceViewedRecord (source := source) obtained.2 before)

/-- Exact entered installation preserves Bool and full reached view, with its owner condition discharged internally. -/
theorem server_install_word_view (direction : Direction) (position : Nat)
    (keyId : U64) (binding : PeerBinding) (kernel : Kernel) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (installKernelWord keyId binding kernel).run before =
      (erasedServerInstallWord (source := source) keyId binding kernel).run (slotView direction position before) := by
  let obtained := installServerKernel keyId binding kernel before.1.1.server.world.world
  have actual_run : (installKernelWord keyId binding kernel).run before =
      pure (obtained.1, replaceRecord obtained.2 before) := by
    simp only [installKernelWord, worldWork, nativeWork, StateT.run, map_pure]
    rfl
  rw [actual_run]
  simp only [map_pure, Prod.map, id_eq, erasedServerInstallWord, StateT.run]
  rw [record_replaced_view direction position obtained.2 before
    (server_install_owners keyId binding kernel _)]
  rfl

/-- The original insertion controller retains every begin/finish branch over the exact entered installer. -/
noncomputable def erasedServerInstallation {Encoded : Type} (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program
    (erasedServerInstallWord (n := n) (source := source) (P := P) (KemSK := KemSK)) control published

/-- The whole insertion controller preserves the actual reply and charged reached state without a success premise. -/
theorem server_installation_view {Encoded : Type} (direction : Direction) (position : Nat)
    (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (Installation.install control published).run before =
      (erasedServerInstallation (source := source) control published).run (slotView direction position before) := by
  unfold Installation.install erasedServerInstallation
    RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program
  cases obtained : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control published with
  | fail error | div => simp only [StateT.run_pure, map_pure]; rfl
  | ok value => cases value with
    | Err previous => simp only [StateT.run_pure, map_pure]; rfl
    | Ok reached =>
      have mapped := congrArg (Functor.map (fun actual : Bool × SlotViewType n source P KemSK =>
        (((⟨reached.previous, reached.next, reached.binding.assigned_key_id, reached.encoded⟩ :
          peer.PublicationFinish Encoded).finish actual.1), actual.2)))
        (server_install_word_view direction position reached.binding.assigned_key_id
          (PeerBinding.ofSession reached.binding) reached.kernel before)
      simpa only [bind_pure_comp, StateT.run_map, Functor.map_map, Prod.map, id_eq] using mapped

/-- Actual publication failure outcomes pass through; only actual success enters the same original installer. -/
noncomputable def erasedAfterPublication {Encoded : Type} (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded) pqxdh.ServerState)) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after
    (erasedServerInstallWord (n := n) (source := source) (P := P) (KemSK := KemSK)) control outcome

/-- Complete actual all-outcome insertion retains every pre-install refusal and entered charge/poststate. -/
theorem after_publication_view {Encoded : Type} (direction : Direction) (position : Nat)
    (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded) pqxdh.ServerState))
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (Installation.after control outcome).run before =
      (erasedAfterPublication (source := source) control outcome).run (slotView direction position before) := by
  cases outcome with
  | fail error | div => simp only [Installation.after, erasedAfterPublication,
      RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after, StateT.run_pure, map_pure]; rfl
  | ok value => cases value with
    | Err previous => simp only [Installation.after, erasedAfterPublication,
        RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after, StateT.run_pure, map_pure]; rfl
    | Ok published => exact server_installation_view direction position control published before

/-- The actual publication and insertion sequence uses the same original intermediate outcome once. -/
noncomputable def erasedPublishInstall {E : Type}
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)
      (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) := do
  let published ← erasedPublication credential writer response
  erasedAfterPublication control published

/-- Entire original publication/installation composes jointly through the SAME reached intermediate state. -/
theorem publish_install_view {E : Type} (direction : Direction) (position : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (Completion.publishInstall credential writer control response).run before =
      (erasedPublishInstall (source := source) credential writer control response).run (slotView direction position before) := by
  simp only [Completion.publishInstall, erasedPublishInstall, StateT.run_bind, map_bind]
  rw [← publication_view direction position credential writer response before]
  simp only [bind_map_left]
  apply bind_congr
  intro actual
  exact after_publication_view direction position control actual.1 actual.2

/-- Actual all-outcome insertion is query-free after its pure begin and physical update. -/
theorem erased_after_publication_queries {Encoded : Type} (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded) pqxdh.ServerState))
    (before : SlotViewType n source P KemSK) :
    ((erasedAfterPublication (source := source) control outcome).run before).AllQueriesSatisfy RetainedServiceQuery := by
  unfold erasedAfterPublication RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after
  cases outcome with
  | fail error | div => exact allQueriesSatisfy_pure _ _
  | ok value => cases value with
    | Err previous => exact allQueriesSatisfy_pure _ _
    | Ok published =>
      change ((erasedServerInstallation (source := source) control published).run before).AllQueriesSatisfy
        RetainedServiceQuery
      unfold erasedServerInstallation RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program
      cases obtained : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control published with
      | fail error | div => exact allQueriesSatisfy_pure _ _
      | ok value => cases value with
        | Err previous => exact allQueriesSatisfy_pure _ _
        | Ok reached =>
          simp only [bind_pure_comp, StateT.run]
          exact allQueriesSatisfy_pure _ _

/-- The entire original publication/insertion sequence supplies its retained-query condition internally. -/
theorem erased_publish_install_queries {E : Type}
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : SlotViewType n source P KemSK) :
    ((erasedPublishInstall (source := source) credential writer control response).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  simp only [erasedPublishInstall, StateT.run_bind]
  exact allQueriesSatisfy_bind (erased_publication_queries credential writer response before)
    (fun actual => erased_after_publication_queries control actual.1 actual.2)

/-- Actual publication/insertion itself has the proved restriction, without a caller predicate. -/
theorem publish_install_queries {E : Type} (direction : Direction) (position : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : State n source P KemSK) :
    ((Completion.publishInstall credential writer control response).run before).AllQueriesSatisfy RetainedServiceQuery := by
  apply (finish_queries_map_iff RetainedServiceQuery (Prod.map id (slotView direction position)) _).mp
  rw [publish_install_view]
  exact erased_publish_install_queries credential writer control response _

/-- The complete original publication/insertion retains original outcomes, entered charges and random compiler counters. -/
theorem publish_install_compiled {E K : Type} (keep : Pqxdh.Bytes → K)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Completion.publishInstall credential writer control response).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedPublishInstall (source := source) credential writer control response).run
          (slotView direction position before))))).run (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto kdf world stop _ _ _
    (publish_install_view direction position credential writer control response before)
    (publish_install_queries direction position credential writer control response before) (next, replay)

/-- The SAME entire original sequence retains the approved stamp, allocation and replay coordinates jointly. -/
theorem publish_install_compiled_stamped {E K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Completion.publishInstall credential writer control response).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedPublishInstall (source := source) credential writer control response).run
          (slotView direction position before))))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop _ _ _
    (publish_install_view direction position credential writer control response before)
    (publish_install_queries direction position credential writer control response before) (next, replay)

#guard_full_output_values publish_install_view includes [publication_view, after_publication_view]
#guard_full_output_values publish_install_compiled includes [finish_prefix_compiled, publish_install_view, publish_install_queries]
#guard_full_output_values publish_install_compiled_stamped includes [finish_prefix_compiled_stamped, publish_install_view, publish_install_queries]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_install_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_install_owners

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replaceViewedRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.replaceViewedRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_replaced_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_replaced_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerInstallWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerInstallWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_install_word_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_install_word_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerInstallation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServerInstallation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_installation_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.server_installation_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAfterPublication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedAfterPublication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_publication_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_publication_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPublishInstall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPublishInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publish_install_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publish_install_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_after_publication_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_after_publication_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_publish_install_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_publish_install_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publish_install_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publish_install_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publish_install_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publish_install_compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publish_install_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publish_install_compiled_stamped
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
