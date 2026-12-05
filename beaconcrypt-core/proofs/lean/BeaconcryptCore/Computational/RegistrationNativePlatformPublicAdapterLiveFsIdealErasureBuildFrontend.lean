-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureBuildService
/-! Actual Build frontend callbacks preserve the original unmasked hash/presence operations, pure pin reply, refusal bit and full reached local state. Outer frontend and fresh rejoin remain the original operations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The original Build AD hash callback uses its SAME unmasked charged response hash. -/
noncomputable def buildAdHash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
    (ServiceM n source P KemSK) := fun request => do
  let digest ← responseHash (RegistrationInputs.hashBytes request)
  pure (.Some (RegistrationAuthenticationShared.digestArray digest))

/-- The same digest-array conversion follows the proved original response hash at its reached view. -/
noncomputable def erasedBuildAdHash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash
    (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)) := fun request => do
  let digest ← erasedResponseHash (RegistrationInputs.hashBytes request)
  pure (.Some (RegistrationAuthenticationShared.digestArray digest))

/-- Actual Build hashing preserves its full original result and reached local view without an extra mask. -/
theorem build_ad_hash_view (direction : Direction) (position : Nat)
    (request : registration.HashRequest) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (buildAdHash request).run before =
      (erasedBuildAdHash (source := source) request).run (slotView direction position before) := by
  have mapped := congrArg (Functor.map (fun actual : CtxDigest × SlotViewType n source P KemSK =>
    (core.option.Option.Some (RegistrationAuthenticationShared.digestArray actual.1), actual.2)))
      (response_hash_view direction position (RegistrationInputs.hashBytes request) before)
  simpa only [buildAdHash, erasedBuildAdHash, bind_pure_comp, StateT.run_map,
    Functor.map_map, Prod.map, id_eq] using mapped

/-- The actual public peer-presence attempt is unmasked and retains its real effect charge. -/
noncomputable def buildPeerPresent (keyId : U64) : ServiceM n source P KemSK Bool :=
  worldWork (effects (.inr (.peerPresent keyId)))

/-- Presence reads the same retained physical peer table and keeps the original administrative charge. -/
noncomputable def erasedBuildPeerPresent (keyId : U64) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) Bool := fun before =>
  pure ((before.1.1.1.world.world.server.bind fun server => server.records.server.peers keyId).isSome,
    chargeViewedSlotKind (source := source) .administrative before)

/-- Every actual presence result retains the same physical table and charged full view, without a mask/frame promise. -/
theorem build_peer_present_view (direction : Direction) (position : Nat) (keyId : U64)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (buildPeerPresent keyId).run before =
      (erasedBuildPeerPresent (source := source) keyId).run (slotView direction position before) := by
  have actual_run : (buildPeerPresent keyId).run before =
      pure ((before.1.1.server.world.world.server.bind fun server => server.records.server.peers keyId).isSome,
        chargeSlotKind .administrative before) := by
    simp only [buildPeerPresent, worldWork, nativeWork, effects, PqxdhRecordLiftInterface.effectKind,
      capability, StateT.run, map_pure]
    rfl
  rw [actual_run]
  simp only [map_pure, Prod.map, id_eq, erasedBuildPeerPresent, StateT.run, slotView_charge_kind]
  rfl

/-- The four real frontend effect families; the pin callback remains its original pure reply. -/
abbrev BuildFrontendQuery := registration.HashRequest ⊕ Unit ⊕ U64 ⊕
  (pqxdh.ServerState × RegistrationNativeSecretWord.Key × RegistrationBoundKeySchedule.PublicInitial)

/-- Exact original frontend reply carriers, including the Rust-valued complete service. -/
abbrev BuildFrontendSpec : OracleSpec BuildFrontendQuery
  | .inl _ => RegistrationServerAdHash.DigestReply
  | .inr (.inl _) | .inr (.inr (.inl _)) => Bool
  | .inr (.inr (.inr _)) => RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)

/-- Original component refusal is distinct from a present divergent Rust reply and retains an already-seen refusal. -/
def buildServiceOutcome (seen : Bool)
    (outcome : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState))) :
    RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × Bool :=
  match outcome with | none => (.div, true) | some result => (result, seen)

/-- The literal original four callbacks retain their private refusal bit over the actual service state. -/
noncomputable def buildFrontendQueries (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    QueryImpl BuildFrontendSpec (StateT Bool (ServiceM n source P KemSK))
  | .inl request => StateT.lift (buildAdHash request)
  | .inr (.inl _) => StateT.lift (platformWork reservePeer)
  | .inr (.inr (.inl keyId)) => StateT.lift (buildPeerPresent keyId)
  | .inr (.inr (.inr (control, reference, initial))) => fun seen =>
      buildServiceOutcome seen <$> Build.service kdf decode allocation
        (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference initial

/-- Exact proved callback state maps retain the SAME original private refusal bit and full reached local view. -/
noncomputable def erasedBuildFrontendQueries (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    QueryImpl BuildFrontendSpec
      (StateT Bool (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)))
  | .inl request => StateT.lift (erasedBuildAdHash request)
  | .inr (.inl _) => StateT.lift (erasedPlatformWork reservePeer)
  | .inr (.inr (.inl keyId)) => StateT.lift (erasedBuildPeerPresent keyId)
  | .inr (.inr (.inr (control, reference, initial))) => fun seen =>
      buildServiceOutcome seen <$> erasedBuildService kdf decode allocation
        (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference initial

/-- Every actual frontend callback supplies its exact reply/refusal/full-state map internally. -/
theorem build_frontend_query_view (direction : Direction) (position : Nat)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : BuildFrontendSpec.Domain) (seen : Bool) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        ((buildFrontendQueries kdf decode allocation credential reservePeer helper writer query).run seen).run before =
      ((erasedBuildFrontendQueries (source := source) kdf decode allocation credential reservePeer helper writer query).run seen).run
        (slotView direction position before) := by
  have lift_view {A : Type} (left : ServiceM n source P KemSK A)
      (right : StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) A)
      (same : Prod.map id (slotView direction position) <$> left.run before =
        right.run (slotView direction position before)) :
      Prod.map id (slotView direction position) <$>
          ((StateT.lift left : StateT Bool (ServiceM n source P KemSK) A).run seen).run before =
        ((StateT.lift right : StateT Bool (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)) A).run seen).run
          (slotView direction position before) := by
    rw [Aux.nested_lift_run, Aux.nested_lift_run, ← same]
    simp only [Functor.map_map]
    rfl
  cases query with
  | inl request => exact lift_view _ _ (build_ad_hash_view direction position request before)
  | inr query => cases query with
    | inl ignored => exact lift_view _ _ (platform_work_view direction position reservePeer before)
    | inr query => cases query with
      | inl keyId => exact lift_view _ _ (build_peer_present_view direction position keyId before)
      | inr request =>
        rcases request with ⟨control, reference, initial⟩
        have mapped := congrArg (Functor.map (fun actual :
          Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) ×
            SlotViewType n source P KemSK => (buildServiceOutcome seen actual.1, actual.2)))
          (build_service_view direction position kdf decode allocation
            (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference initial before)
        have map_apply {A B S : Type} (f : A → B) (work : StateT S (OracleComp ServiceSpec) A) (state : S) :
            (f <$> work) state = (fun actual => (f actual.1, actual.2)) <$> work state := by
          change (f <$> work).run state = _
          rw [StateT.run_map]
          rfl
        simpa only [buildFrontendQueries, erasedBuildFrontendQueries, StateT.run, map_apply,
          Functor.map_map, Prod.map, id_eq] using mapped

/-- Joint callback maps lift through the SAME adaptive free frontend program and reached refusal bit. -/
theorem build_frontend_program_view {I S T A : Type} {spec : OracleSpec I}
    (project : S → T) (left : QueryImpl spec (StateT Bool (StateT S (OracleComp ServiceSpec))))
    (right : QueryImpl spec (StateT Bool (StateT T (OracleComp ServiceSpec))))
    (leaf : ∀ query seen before, Prod.map id project <$> ((left query).run seen).run before =
      ((right query).run seen).run (project before))
    (work : OracleComp spec A) (seen : Bool) (before : S) :
    Prod.map id project <$> ((simulateQ left work).run seen).run before =
      ((simulateQ right work).run seen).run (project before) := by
  induction work using OracleComp.inductionOn generalizing seen before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]; rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [← leaf query seen before]
    simp only [bind_map_left]
    apply bind_congr
    intro actual
    exact ih actual.1.1 actual.1.2 actual.2

/-- The SAME original one-use frontend runs only its four actual callback families and pure pin reply. -/
def buildFrontendCore {m : Type → Type} [Monad m] (implementation : QueryImpl BuildFrontendSpec m)
    (handle : Nat) (application : Option (Slice U8)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
    (fun request => implementation (.inl request)) (fun pin => pure (.ok (.Some pin)))
    (implementation (.inr (.inl ()))) (fun keyId => implementation (.inr (.inr (.inl keyId))))
    (fun control reference initial => implementation (.inr (.inr (.inr (control, reference, initial)))))
    handle application

/-- The original one-use frontend AST keeps the same entering frontend and actual application argument. -/
def buildFrontendWork (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :=
  (buildFrontendCore (fun query => (BuildFrontendSpec.query query : OracleComp BuildFrontendSpec _)) handle application).run before

/-- A common lawful interpreter folds the exact original frontend AST without a whole-body caller certificate. -/
theorem build_frontend_fold {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl BuildFrontendSpec m) (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    simulateQ implementation (buildFrontendWork handle application before) =
      (buildFrontendCore implementation handle application).run before := by
  unfold buildFrontendWork buildFrontendCore
  rw [BuildFrontend.build_frontend_map (simulateQ_isMonadHom implementation)]
  simp only [simulateQ_spec_query, simulateQ_pure]

/-- The actual public frontend starts false, preserves its returned frontend and recovers only the real component refusal. -/
theorem actual_build_frontend_run (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    (Build.frontend (n := n) (KemSK := KemSK) kdf decode allocation credential reservePeer helper writer handle application).run before =
      (fun finished => ((if finished.2 then none else some finished.1.1), finished.1.2)) <$>
        (simulateQ (buildFrontendQueries (n := n) (KemSK := KemSK) kdf decode allocation credential reservePeer helper writer)
          (buildFrontendWork handle application before)).run false := by
  rw [build_frontend_fold]
  change (do
    let finished ← ((buildFrontendCore
      (buildFrontendQueries (n := n) (KemSK := KemSK) kdf decode allocation credential reservePeer helper writer)
      handle application).run before).run false
    pure ((if finished.2 then none else some finished.1.1), finished.1.2)) = _
  rw [bind_pure_comp]

/-- The same original frontend runs its proved callback maps from the same false refusal bit. -/
noncomputable def erasedBuildFrontend (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) := fun before =>
  (fun finished => ((if finished.2 then none else some finished.1.1), finished.1.2)) <$>
    (simulateQ (erasedBuildFrontendQueries (n := n) (KemSK := KemSK) kdf decode allocation credential reservePeer helper writer)
      (buildFrontendWork handle application before)).run false

/-- The ENTIRE original one-use frontend keeps its returned frontend, original reply and full reached local view jointly. -/
theorem build_frontend_view (direction : Direction) (position : Nat)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        ((Build.frontend kdf decode allocation credential reservePeer helper writer handle application).run frontend).run before =
      (erasedBuildFrontend (source := source) kdf decode allocation credential reservePeer helper writer handle application frontend).run
        (slotView direction position before) := by
  rw [actual_build_frontend_run]
  unfold erasedBuildFrontend
  simp only [StateT.run_map]
  rw [← build_frontend_program_view (slotView direction position)
    (buildFrontendQueries kdf decode allocation credential reservePeer helper writer)
    (erasedBuildFrontendQueries kdf decode allocation credential reservePeer helper writer)
    (build_frontend_query_view direction position kdf decode allocation credential reservePeer helper writer)
    (buildFrontendWork handle application frontend) false before]
  simp only [Functor.map_map]
  rfl

#guard_full_output_values build_frontend_query_view includes [build_ad_hash_view, build_peer_present_view, build_service_view]
#guard_full_output_values build_frontend_view includes [actual_build_frontend_run, build_frontend_program_view, build_frontend_query_view]
#guard_full_output_values build_frontend_fold includes [BuildFrontend.build_frontend_map, simulateQ_isMonadHom]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildAdHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildAdHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBuildAdHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBuildAdHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_ad_hash_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_ad_hash_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildPeerPresent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildPeerPresent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBuildPeerPresent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBuildPeerPresent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_peer_present_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_peer_present_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.BuildFrontendQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.BuildFrontendQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.BuildFrontendSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.BuildFrontendSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildServiceOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildServiceOutcome

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildFrontendQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildFrontendQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBuildFrontendQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBuildFrontendQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_frontend_query_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_frontend_query_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_frontend_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_frontend_program_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildFrontendCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildFrontendCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildFrontendWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.buildFrontendWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_frontend_fold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_frontend_fold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_build_frontend_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_build_frontend_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBuildFrontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedBuildFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_frontend_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_frontend_view
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
