-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBuildService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentAuxInterpret
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotBuildFrontendSource

/-! The actual take/cancel/completion frontend uses the same component schedule and full initial body at every selected cell. Concrete callback equations and supported-prefix facts are supplied internally to the existing conditional full-state projection API; the private refusal bit is eliminated using the original literal native lifts. No selected nonce admission, freshness or caller whole-body certificate is added. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

private inductive Query where
  | hash (request : registration.HashRequest)
  | reserve
  | present (keyId : U64)
  | service (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
      (initial : RegistrationBoundKeySchedule.PublicInitial)

private abbrev Spec : OracleSpec Query
  | .hash _ => RegistrationServerAdHash.DigestReply
  | .reserve | .present _ => Bool
  | .service _ _ _ => RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)

private noncomputable def compQueries (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    QueryImpl Spec (StateT Bool (ServiceM n source P KemSK))
  | .hash request => StateT.lift (do
      let digest ← responseHash (RegistrationInputs.hashBytes request)
      pure (.Some (RegistrationAuthenticationShared.digestArray digest)))
  | .reserve => StateT.lift (platformWork reservePeer)
  | .present keyId => StateT.lift (worldWork (effects (.inr (.peerPresent keyId))))
  | .service control reference initial => fun seen =>
      (fun outcome => match outcome with | none => (.div, true) | some result => (result, seen)) <$>
        Build.service crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
          credential writer control reference initial

section Native
variable {I Reader Response : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]

private noncomputable def nativeCallbacks
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (credential : RegistrationNativeMldsa.Credential source)
    (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    QueryImpl Spec (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .hash request => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.adHashH request
  | .reserve => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH reservePeer
  | .present keyId => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH (.inr (.peerPresent keyId)))
  | .service control reference initial =>
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildServiceH setup codec credential view failure allocation erased
        helper writer control reference initial

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (erased : commitment.CommitmentTranscript) (credential : RegistrationNativeMldsa.Credential source)
variable (reservePeer : StateT P ProbComp Bool)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

private noncomputable abbrev nativeQueries : QueryImpl Spec (StateT Bool
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK))) :=
  fun query => StateT.lift (nativeCallbacks setup codec view failure allocation erased credential reservePeer helper writer query)

private noncomputable abbrev compInterpreted (decode : RawDecoder) : QueryImpl Spec
    (StateT ((Bool × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) ProbComp) :=
  Aux.interpret decode setup.source.crypto (CellService.keyAt setup.source world (direction, ordinal))
    setup.source world stop direction ordinal (compQueries setup.source decode allocation credential reservePeer helper writer)

private noncomputable abbrev nativeInterpreted : QueryImpl Spec
    (StateT (Bool × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ProbComp) :=
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.nativeInterpret setup.source world stop
    (nativeQueries setup codec view failure allocation erased credential reservePeer helper writer)

omit primitive in
private theorem hash_query_run (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (request : registration.HashRequest) (seen : Bool) (before : State n source P KemSK) :
    ((compQueries crypto decode allocation credential reservePeer helper writer (.hash request)).run seen).run before =
      (fun result => ((.Some (RegistrationAuthenticationShared.digestArray result.1), seen), result.2)) <$>
        (responseHash (RegistrationInputs.hashBytes request)).run before := by
  unfold compQueries
  rw [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.nested_lift_run, bind_pure_comp]
  simp only [StateT.run_map, Functor.map_map]

omit primitive in
private theorem pure_apply {A S : Type} {m : Type → Type} [Monad m]
    (value : A) (state : S) : (pure value : StateT S m A) state = pure (value, state) := rfl

omit primitive in
private theorem service_query_run (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (seen : Bool) :
    (compQueries (n := n) (KemSK := KemSK) crypto decode allocation credential reservePeer helper writer
      (.service control reference initial)).run seen =
      (fun outcome => match outcome with | none => (.div, true) | some result => (result, seen)) <$>
        Build.service crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
          credential writer control reference initial := rfl

private theorem query_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (decode : RawDecoder)
    (query : Spec.Domain) (seen : Bool) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    Prod.map id (fun state : (Bool × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) =>
      (state.1.1, projectState (CellService.keyAt setup.source world (direction, ordinal)) state.2.2.cache state.1.2)) <$>
      (compInterpreted setup allocation credential reservePeer helper writer world stop direction ordinal decode query).run
        ((seen, before), ctx) =
      (nativeInterpreted setup codec view failure allocation erased credential reservePeer helper writer world stop query).run
        (seen, projectState (CellService.keyAt setup.source world (direction, ordinal)) ctx.2.cache before) := by
  rw [Aux.query_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.native_query_run]
  simp only [Functor.map_map, Prod.map_def, id_eq]
  cases query with
  | hash request =>
      rw [hash_query_run]
      simp only [nativeQueries, nativeCallbacks, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.nested_lift_run,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.adHashH, bind_pure_comp,
        StateT.run_map, simulateQ_map, Functor.map_map]
      simpa only [Functor.map_map] using congrArg
        (fun actual => (fun result => (core.option.Option.Some (RegistrationAuthenticationShared.digestArray result.1.1), (seen, result.1.2))) <$> actual)
        (response_hash_source decode setup.source.crypto
          (CellService.keyAt setup.source world (direction, ordinal)) setup.source world stop direction ordinal
          (RegistrationInputs.hashBytes request) before ctx held)
  | reserve =>
      simp only [compQueries, nativeQueries, nativeCallbacks, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.nested_lift_run,
        simulateQ_map, StateT.run_map, Component.slot_platform_run, Initial.native_platform_run,
        Functor.map_map, commit_platform_source]
      rfl
  | present keyId =>
      simp only [compQueries, nativeQueries, nativeCallbacks, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.nested_lift_run,
        world_work_run, source_world_work_run]
      simp only [effects, capability, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH, StateT.run,
        simulateQ_pure, pure_apply, map_pure]
      apply congrArg pure
      apply Prod.ext
      · simp only [projectState, projectWord, projectNative, projectEnvironment, projectRecord, chargeKind,
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH]
        cases previous : before.1.1.server.world.world.server <;>
          simp [RawCtxGenericRoleStorage.mapServer]
      · rfl
  | service control reference initial =>
      rw [service_query_run]
      simp only [nativeQueries, nativeCallbacks, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.nested_lift_run,
        StateT.run_map, simulateQ_map, Functor.map_map]
      simpa only [Functor.map_map] using congrArg
        (fun actual => (fun result =>
          ((match result.1 with | none => (RustM.div, true) | some value => (value, seen)).1,
            ((match result.1 with | none => (RustM.div, true) | some value => (value, seen)).2, result.2))) <$> actual)
        (BuildSource.service_source setup codec view converted failure length decode world stop direction ordinal
          allocation erased credential helper writer control reference initial before ctx.1 ctx.2 held)

omit primitive in
private theorem present_prefix (decode : RawDecoder) (key : CtxKey) (keyId : U64)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Bool × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode setup.source.crypto key)
      (simulateQ (evaluateCells setup.source world stop direction ordinal)
        ((worldWork (effects (.inr (.peerPresent keyId)))).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [world_work_run] at supported
  simp only [effects, capability, StateT.run, pure_apply, simulateQ_pure, map_pure,
    support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact charge_state_prefix (PqxdhRecordLiftInterface.effectKind (n := n) (.inr (.peerPresent keyId))) key before ctx held

omit primitive in
private theorem query_prefix (decode : RawDecoder) (query : Spec.Domain) (seen : Bool)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before)
    (result : Spec.Range query × ((Bool × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support
      ((compInterpreted setup allocation credential reservePeer helper writer world stop direction ordinal decode query).run
        ((seen, before), ctx))) :
    PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) result.2.2 result.2.1.2 := by
  rw [Aux.query_run, support_map] at supported
  obtain ⟨raw, rawSupported, rfl⟩ := supported
  cases query with
  | hash request =>
      rw [hash_query_run] at rawSupported
      simp only [simulateQ_map, StateT.run_map, support_map] at rawSupported
      obtain ⟨next, reached, rfl⟩ := rawSupported
      exact response_hash_prefix decode setup.source.crypto _ setup.source world stop direction ordinal
        (RegistrationInputs.hashBytes request) before ctx held next reached
  | reserve =>
      simp only [compQueries, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.nested_lift_run, simulateQ_map, StateT.run_map, support_map] at rawSupported
      obtain ⟨next, reached, rfl⟩ := rawSupported
      exact platform_work_prefix decode setup.source.crypto _ setup.source world stop direction ordinal
        reservePeer before ctx held next reached
  | present keyId =>
      simp only [compQueries, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.nested_lift_run, simulateQ_map, StateT.run_map, support_map] at rawSupported
      obtain ⟨next, reached, rfl⟩ := rawSupported
      exact present_prefix setup world stop direction ordinal decode _ keyId before ctx held next reached
  | service control reference initial =>
      rw [service_query_run] at rawSupported
      simp only [StateT.run_map, simulateQ_map, support_map] at rawSupported
      obtain ⟨next, reached, rfl⟩ := rawSupported
      exact BuildSource.service_prefix decode setup.source.crypto _ setup.source world stop direction ordinal
        allocation credential helper writer
        control reference initial before ctx held next reached

private theorem program_source {A : Type}
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (decode : RawDecoder)
    (work : OracleComp Spec A) (seen : Bool) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    Prod.map id (fun state : (Bool × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) =>
      (state.1.1, projectState (CellService.keyAt setup.source world (direction, ordinal)) state.2.2.cache state.1.2)) <$>
      (simulateQ (compInterpreted setup allocation credential reservePeer helper writer world stop direction ordinal decode) work).run
        ((seen, before), ctx) =
      (simulateQ (nativeInterpreted setup codec view failure allocation erased credential reservePeer helper writer world stop) work).run
        (seen, projectState (CellService.keyAt setup.source world (direction, ordinal)) ctx.2.cache before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' _ _
    (fun state => PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) state.2 state.1.2)
    (fun state => (state.1.1, projectState (CellService.keyAt setup.source world (direction, ordinal)) state.2.2.cache state.1.2))
    (fun query state held => query_prefix setup allocation credential reservePeer helper writer world stop direction ordinal
      decode query state.1.1 state.1.2 state.2 held)
    (fun query state held => query_source setup codec view failure allocation erased credential reservePeer helper writer
      world stop direction ordinal converted length decode query state.1.1 state.1.2 state.2 held)
    work ((seen, before), ctx) held

omit primitive in
private def frontendCore {m : Type → Type} [Monad m] (impl : QueryImpl Spec m)
    (handle : Nat) (application : Option (Slice U8)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
    (fun request => impl (.hash request)) (fun pin => pure (.ok (.Some pin))) (impl .reserve)
    (fun keyId => impl (.present keyId)) (fun control reference initial => impl (.service control reference initial))
    handle application

omit primitive in
private theorem frontend_run_fold {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl Spec m)
    (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    simulateQ impl ((frontendCore (fun query => (Spec.query query : OracleComp Spec _)) handle application).run before) =
      (frontendCore impl handle application).run before := by
  unfold frontendCore
  rw [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.build_frontend_map (simulateQ_isMonadHom impl)]
  simp only [simulateQ_spec_query, simulateQ_pure]

omit primitive in
private theorem actual_frontend_run (decode : RawDecoder) (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    (Build.frontend (n := n) (KemSK := KemSK) setup.source decode allocation credential reservePeer helper writer handle application).run before =
      (fun finished => ((if finished.2 then none else some finished.1.1), finished.1.2)) <$>
        ((simulateQ (compQueries (n := n) (KemSK := KemSK) setup.source decode allocation credential reservePeer helper writer)
          ((frontendCore (fun query => (Spec.query query : OracleComp Spec _)) handle application).run before)).run false) := by
  rw [frontend_run_fold]
  change (do
    let finished ← ((frontendCore (compQueries (n := n) (KemSK := KemSK) setup.source decode allocation credential reservePeer helper writer)
      handle application).run before).run false
    pure ((if finished.2 then none else some finished.1.1), finished.1.2)) = _
  rw [bind_pure_comp]

omit primitive in
/-- The actual complete frontend derives its reached combined prefix from its own callbacks and gates, retaining every changing auxiliary, Word and CTX coordinate. -/
theorem frontend_prefix
    (decode : RawDecoder) (handle : Nat) (application : Option (Slice U8))
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before)
    (result : (((Option (RustM (Option (U64 × alloc.vec.Vec U8))) ×
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode setup.source.crypto
      (CellService.keyAt setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells setup.source world stop direction ordinal)
        (((Build.frontend setup.source decode allocation credential reservePeer helper writer handle application).run frontend).run before))).run ctx)) :
    PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) result.2 result.1.2 := by
  rw [actual_frontend_run] at supported
  simp only [StateT.run_map, simulateQ_map, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  have actual : (raw.1.1.1, ((raw.1.1.2, raw.1.2), raw.2)) ∈ support
      ((simulateQ (compInterpreted setup allocation credential reservePeer helper writer world stop direction ordinal decode)
        ((frontendCore (fun query => (Spec.query query : OracleComp Spec _)) handle application).run frontend)).run
          ((false, before), ctx)) := by
    rw [Aux.program_run, support_map]
    exact ⟨raw, reached, rfl⟩
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (compInterpreted setup allocation credential reservePeer helper writer world stop direction ordinal decode)
    (fun state => PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) state.2 state.1.2)
    (fun query state held => query_prefix setup allocation credential reservePeer helper writer world stop direction ordinal
      decode query state.1.1 state.1.2 state.2 held)
    _ ((false, before), ctx) held _ actual

/-- The literal complete component frontend restores its original ABI and full reached Word at every selected cell, deriving all callback laws and the private refusal bit internally. -/
theorem frontend_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (decode : RawDecoder)
    (handle : Nat) (application : Option (Slice U8))
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    (fun result => (result.1.1,
      projectState (CellService.keyAt setup.source world (direction, ordinal)) result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto (CellService.keyAt setup.source world (direction, ordinal)))
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          (((Build.frontend setup.source decode allocation credential reservePeer helper writer handle application).run frontend).run before))).run ctx =
      (fun result => ((some result.1.1, result.1.2), result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
            RegistrationNativePlatformPublicAdapterLiveFsHandleWord.adHashH
            RegistrationNativePlatformPublicAdapterLiveFsHandleWord.pinSelectionH
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH reservePeer)
            (fun keyId => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
              (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH (.inr (.peerPresent keyId))))
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildServiceH setup codec credential view failure allocation
              erased helper writer) handle application).run frontend).run
            (projectState (CellService.keyAt setup.source world (direction, ordinal)) ctx.2.cache before)) := by
  have nativeFold : frontendCore
      (nativeCallbacks (n := n) setup codec view failure allocation erased credential reservePeer helper writer) handle application =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.adHashH
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.pinSelectionH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH reservePeer)
        (fun keyId => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH (.inr (.peerPresent keyId))))
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildServiceH setup codec credential view failure allocation
          erased helper writer) handle application := rfl
  let work := (frontendCore (fun query => (Spec.query query : OracleComp Spec _)) handle application).run frontend
  have law := program_source setup codec view failure allocation erased credential reservePeer helper writer
    world stop direction ordinal converted length decode work false before ctx held
  rw [Aux.program_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.native_program_run] at law
  simp only [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.lift_program_run, StateT.run_map, simulateQ_map, Functor.map_map,
    Prod.map_def, id_eq] at law
  have transported := congrArg (fun actual =>
    (fun result => ((if result.2.1 then none else some result.1.1, result.1.2), result.2.2)) <$> actual) law
  dsimp only [work] at transported
  simp only [frontend_run_fold] at transported
  rw [nativeFold] at transported
  rw [actual_frontend_run]
  simp only [StateT.run_map, simulateQ_map, Functor.map_map, frontend_run_fold]
  simpa only [Functor.map_map, Bool.false_eq_true, ↓reduceIte] using transported

end Native

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.frontend_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.frontend_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.frontend_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.frontend_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.frontend_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildSource.service_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.response_hash_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_work_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.frontend_prefix includes [
  OracleComp.simulateQ_run_preserves_inv_of_query,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.program_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.frontend_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildSource.service_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.response_hash_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.build_frontend_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.frontend_source includes [
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv',
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.program_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.native_program_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.lift_program_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.frontend_source excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.frontend_source_away,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSchedule.service_source_away,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.ScheduleFresh]
