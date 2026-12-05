-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureSchedule
/-! Original publication callbacks retain the counted credential sampler, charged shared hash, full signing payload/attempt and actual reached writer/P state. No source-prefix certificate is added. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual credential sampler keeps one original counted work and complete reached state. -/
theorem sampled_word_view {A : Type} (direction : Direction) (position : Nat)
    (work : ProbComp A) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (sampledWord work).run before =
      (erasedPrimitiveWork (source := source) (sampledPrimitive work)).run (slotView direction position before) := by
  simp only [sampledWord, sampled, worldWork, nativeWork, addUniform,
    sampledPrimitive, addViewedUniform, erasedPrimitiveWork, StateT.run, bind_pure_comp, Functor.map_map]
  rfl

/-- Original response hashing retains its real effect charge before the same hash/cache update. -/
noncomputable def erasedResponseHash (bytes : Pqxdh.Bytes) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) CtxDigest :=
  erasedPrimitiveWork (source := source) (fun current =>
    (hashPrimitive bytes).run (chargeViewedKind .hash current))

/-- The actual unmasked response hash has the SAME digest and full reached local view. -/
theorem response_hash_view (direction : Direction) (position : Nat) (bytes : Pqxdh.Bytes)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (responseHash bytes).run before =
      (erasedResponseHash (source := source) bytes).run (slotView direction position before) := by
  simp only [responseHash, worldWork, nativeWork, effects, PqxdhRecordLiftInterface.effectKind,
    capability, publicHash, chargeKind, afterPublicHash, erasedResponseHash, hashPrimitive,
    chargeViewedKind, erasedPrimitiveWork, StateT.run, bind_pure_comp, Functor.map_map]
  rfl

/-- The full original signing attempt appends at the SAME reached state, retaining its exact payload and digest. -/
def signingViewedState (receipt : RegistrationSigningShared.Receipt)
    (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  let server := before.1.1.1
  let marked := { server with world := { server.world with signing := server.world.signing ++ [receipt] } }
  ((replaceViewedServer (source := source) marked before.1.1, before.1.2.1, before.1.2.2), before.2)

/-- Appending that exact attempt retains every other current/saved projection. -/
theorem signing_state_view (direction : Direction) (position : Nat)
    (receipt : RegistrationSigningShared.Receipt) (before : State n source P KemSK) :
    slotView direction position (signingState receipt before) =
      signingViewedState (source := source) receipt (slotView direction position before) := rfl

/-- Actual response signing uses the original owned sampler and appends the SAME returned attempt. -/
noncomputable def erasedSigning (credential : RegistrationNativeMldsa.Credential source) :
    QueryImpl RegistrationSigningShared.Spec (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec))
  | .hash request => erasedResponseHash (source := source) (RegistrationInputs.hashBytes request)
  | .sign request payload digest => fun before =>
      (fun actual => (actual.1, signingViewedState (source := source)
        ⟨⟨request.public_key, payload, RegistrationSigningTrace.replyBytes actual.1⟩, digest⟩ actual.2)) <$>
        (erasedPrimitiveWork (source := source)
          (sampledPrimitive (RegistrationNativeMldsa.owned source credential request))).run before

/-- Every original signing request has one exact original reply/full-state law with no source-prefix premise. -/
theorem signing_query_view (direction : Direction) (position : Nat)
    (credential : RegistrationNativeMldsa.Credential source) (query : RegistrationSigningShared.Spec.Domain)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (signing credential query).run before =
      (erasedSigning (source := source) credential query).run (slotView direction position before) := by
  cases query with
  | hash request => exact response_hash_view direction position (RegistrationInputs.hashBytes request) before
  | sign request payload digest =>
    have mapped := congrArg (Functor.map (fun actual : RegistrationSigningShared.SignReply × SlotViewType n source P KemSK =>
      (actual.1, signingViewedState (source := source)
        ⟨⟨request.public_key, payload, RegistrationSigningTrace.replyBytes actual.1⟩, digest⟩ actual.2)))
      (sampled_word_view direction position (RegistrationNativeMldsa.owned source credential request) before)
    have bind_apply {A B : Type} (work : ServiceM n source P KemSK A)
        (next : A → ServiceM n source P KemSK B) (state : State n source P KemSK) :
        (work >>= next) state = (do let actual ← work state; next actual.1 actual.2) := rfl
    have map_apply {A B : Type} (f : A → B) (work : ServiceM n source P KemSK A)
        (state : State n source P KemSK) :
        (f <$> work) state = (fun actual => (f actual.1, actual.2)) <$> work state := by
      change (f <$> work).run state = _
      rw [StateT.run_map]
      rfl
    simpa only [signing, erasedSigning, StateT.run, bind_apply, map_apply, signingReceipt,
      map_pure, bind_pure_comp, Functor.map_map, Prod.map, id_eq, signing_state_view] using mapped

/-- Exact per-query state maps lift over the SAME arbitrary free program, with no inverse or state-frame condition. -/
theorem publication_state_program_view {I S T A : Type} {spec : OracleSpec I}
    (project : S → T) (left : QueryImpl spec (StateT S (OracleComp ServiceSpec)))
    (right : QueryImpl spec (StateT T (OracleComp ServiceSpec)))
    (leaf : ∀ query before, Prod.map id project <$> (left query).run before = (right query).run (project before))
    (work : OracleComp spec A) (before : S) :
    Prod.map id project <$> (simulateQ left work).run before = (simulateQ right work).run (project before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]; rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [← leaf query before]
    simp only [bind_map_left]
    apply bind_congr
    intro actual
    exact ih actual.1 actual.2

/-- Actual response encoding retains the SAME original writer AST and full reached platform state. -/
noncomputable def erasedEncodeResponse {E : Type}
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)
      (RustM (core.option.Option (alloc.vec.Vec U8))) :=
  RegistrationNativePlatformSourceCompletion.encodeWith
    (fun query => erasedPlatformWork (source := source) (writer query)) view

/-- The entire original encoder preserves its exact Rust outcome and projected complete reached state. -/
theorem encode_response_view {E : Type} (direction : Direction) (position : Nat)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (encodeResponse writer view).run before =
      (erasedEncodeResponse (source := source) writer view).run (slotView direction position before) := by
  unfold encodeResponse erasedEncodeResponse RegistrationNativePlatformSourceCompletion.encodeWith
  exact publication_state_program_view (slotView direction position)
    (fun query => platformWork (writer query)) (fun query => erasedPlatformWork (writer query))
    (fun query state => platform_work_view direction position (writer query) state) _ before

/-- Original publication uses only its real signing and response-writing callbacks. -/
noncomputable def erasedPublicationQueries {E : Type}
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    QueryImpl Publication.Spec (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec))
  | .inl query => erasedSigning (source := source) credential query
  | .inr view => erasedEncodeResponse (source := source) writer view

/-- Each real publication callback has an unconditional original joint reply/state law. -/
theorem publication_query_view {E : Type} (direction : Direction) (position : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : Publication.Spec.Domain) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (Publication.queries credential writer query).run before =
      (erasedPublicationQueries (source := source) credential writer query).run
        (slotView direction position before) := by
  cases query with
  | inl query => exact signing_query_view direction position credential query before
  | inr view => exact encode_response_view direction position writer view before

/-- Run the SAME fixed original private-publication AST over its proved exact state-map callbacks. -/
noncomputable def erasedPublication {E K : Type}
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) :=
  simulateQ (erasedPublicationQueries (n := n) (KemSK := KemSK) credential writer) (Publication.work pending)

/-- The complete original publication preserves full signing payloads, writer outcomes and SAME reached state. -/
theorem publication_view {E K : Type} (direction : Direction) (position : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (Publication.publish credential writer pending).run before =
      (erasedPublication (source := source) credential writer pending).run (slotView direction position before) := by
  rw [← Publication.publish_fold]
  exact publication_state_program_view (slotView direction position)
    (Publication.queries credential writer) (erasedPublicationQueries credential writer)
    (publication_query_view direction position credential writer) _ before

/-- Actual signing and writer callbacks internally exclude selected raw-opening requests. -/
theorem publication_callback_queries {E : Type}
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : Publication.Spec.Domain) (before : SlotViewType n source P KemSK) :
    ((erasedPublicationQueries (source := source) credential writer query).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  cases query with
  | inl query => cases query with
    | hash request =>
      simp only [erasedPublicationQueries, erasedSigning, erasedResponseHash, erasedPrimitiveWork,
        hashPrimitive, StateT.run, bind_pure_comp, finish_queries_map_iff]
      simp only [Known.hash, ctxQueries, simulateQ_spec_query, allQueriesSatisfy_query_iff,
        RetainedServiceQuery, RetainedKnownQuery]
    | sign request payload digest =>
      simpa only [erasedPublicationQueries, erasedSigning, erasedPrimitiveWork, sampledPrimitive,
        StateT.run, bind_pure_comp, finish_queries_map_iff] using
        finish_coin_queries ((simulateQ PqxdhRecordLiftWorld.countCoin
          (RegistrationNativeMldsa.owned source credential request)).run 0)
  | inr view =>
    unfold erasedPublicationQueries erasedEncodeResponse RegistrationNativePlatformSourceCompletion.encodeWith
    apply finish_queries_state
    intro request state
    exact bundle_platform_queries (writer request) state

/-- The SAME entire original private-publication AST supplies the retained-query property internally. -/
theorem erased_publication_queries {E L : Type}
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response L)
    (before : SlotViewType n source P KemSK) :
    ((erasedPublication (source := source) credential writer pending).run before).AllQueriesSatisfy
      RetainedServiceQuery := by
  unfold erasedPublication
  apply finish_queries_state
  exact publication_callback_queries credential writer

/-- The actual publication itself supplies that restriction without a caller predicate. -/
theorem publication_queries {E L : Type} (direction : Direction) (position : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response L)
    (before : State n source P KemSK) :
    ((Publication.publish credential writer pending).run before).AllQueriesSatisfy RetainedServiceQuery := by
  apply (finish_queries_map_iff RetainedServiceQuery (Prod.map id (slotView direction position)) _).mp
  rw [publication_view]
  exact erased_publication_queries credential writer pending _

/-- Complete original publication crosses the random compiler with original writer/signing outcomes and counters. -/
theorem publication_compiled {E K L : Type} (keep : Pqxdh.Bytes → K)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response L)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Publication.publish credential writer pending).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedPublication (source := source) credential writer pending).run (slotView direction position before))))).run
      (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto kdf world stop _ _ _
    (publication_view direction position credential writer pending before)
    (publication_queries direction position credential writer pending before) (next, replay)

/-- The SAME complete publication preserves the approved stamp, allocation and replay counters jointly. -/
theorem publication_compiled_stamped {E K L C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response L)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (simulateQ (evaluateCells kdf world stop direction position)
        ((Publication.publish credential writer pending).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position)
        ((erasedPublication (source := source) credential writer pending).run (slotView direction position before))))).run
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop _ _ _
    (publication_view direction position credential writer pending before)
    (publication_queries direction position credential writer pending before) (next, replay)

#guard_full_output_values publication_view includes [Publication.publish_fold, publication_state_program_view, publication_query_view]
#guard_full_output_values publication_compiled includes [finish_prefix_compiled, publication_view, publication_queries]
#guard_full_output_values publication_compiled_stamped includes [finish_prefix_compiled_stamped, publication_view, publication_queries]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sampled_word_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.sampled_word_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedResponseHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedResponseHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.response_hash_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.response_hash_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.signingViewedState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.signingViewedState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.signing_state_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.signing_state_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSigning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSigning

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.signing_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.signing_query_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publication_state_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publication_state_program_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedEncodeResponse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedEncodeResponse

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.encode_response_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.encode_response_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPublicationQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPublicationQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publication_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publication_query_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPublication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPublication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publication_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publication_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publication_callback_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publication_callback_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_publication_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_publication_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publication_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publication_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publication_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publication_compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publication_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publication_compiled_stamped
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
