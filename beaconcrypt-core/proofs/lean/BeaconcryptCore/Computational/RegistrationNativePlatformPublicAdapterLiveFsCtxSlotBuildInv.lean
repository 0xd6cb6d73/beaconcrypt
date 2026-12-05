-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotBuildService

/-! Actual frontend preservation uses its closed AD, reservation, occupancy and completion callbacks. Private control bookkeeping, the complete Word and the entire CTX state all retain their actual reached values under the existing full-run state transports. Concrete callback invariants and the actual frontend syntax are supplied internally, without a caller whole-body or source certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}
variable (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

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

private noncomputable def queries : QueryImpl Spec (StateT Bool (ServiceM n source P KemSK))
  | .hash request => StateT.lift (do
      let digest ← responseHash (RegistrationInputs.hashBytes request)
      pure (.Some (RegistrationAuthenticationShared.digestArray digest)))
  | .reserve => StateT.lift (platformWork reservePeer)
  | .present keyId => StateT.lift (worldWork (effects (.inr (.peerPresent keyId))))
  | .service control reference initial => fun seen =>
      (fun outcome => match outcome with | none => (.div, true) | some result => (result, seen)) <$>
        Build.service crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
          credential writer control reference initial

private noncomputable def interpreted
    (real : Bool) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) :
    QueryImpl Spec (StateT ((Bool × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) ProbComp) :=
  ((Known.source real decode ctxCrypto key).mapStateTBase
    ((evaluateCells crypto world stop direction ordinal).mapStateTBase
      (queries crypto decode allocation credential reservePeer helper writer).flattenStateT)).flattenStateT

private theorem interpreted_query_run
    (real : Bool) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : Spec.Domain) (seen : Bool) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (interpreted crypto decode allocation credential reservePeer helper writer real ctxCrypto key world stop direction ordinal query).run
      ((seen, before), ctx) =
      (fun result => (result.1.1.1, ((result.1.1.2, result.1.2), result.2))) <$>
        (simulateQ (Known.source real decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            (((queries crypto decode allocation credential reservePeer helper writer query).run seen).run before))).run ctx := by
  simp only [interpreted, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run_mk,
    simulateQ_map, StateT.run_map, Functor.map_map]

private theorem interpreted_program_run {A : Type}
    (real : Bool) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp Spec A) (seen : Bool) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (interpreted crypto decode allocation credential reservePeer helper writer real ctxCrypto key world stop direction ordinal)
      work).run ((seen, before), ctx) =
      (fun result => (result.1.1.1, ((result.1.1.2, result.1.2), result.2))) <$>
        (simulateQ (Known.source real decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            (((simulateQ (queries crypto decode allocation credential reservePeer helper writer) work).run seen).run before))).run ctx := by
  unfold interpreted
  rw [OracleComp.simulateQ_flattenStateT_run]
  rw [← QueryImpl.simulateQ_mapStateTBase_run, ← QueryImpl.simulateQ_mapStateTBase_run]
  rw [OracleComp.simulateQ_flattenStateT_run]
  simp only [bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map]

private theorem pure_apply {A S : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

private theorem present_prefix
    (ctxCrypto : Pqxdh.Crypto) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (keyId : U64)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Bool × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source true decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((worldWork (effects (.inr (.peerPresent keyId)))).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [world_work_run] at supported
  simp only [effects, capability, StateT.run, pure_apply, simulateQ_pure, map_pure,
    support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact charge_state_prefix (effectKind (n := n) (.inr (.peerPresent keyId))) key before ctx held

private theorem service_query_run (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (seen : Bool) :
    (queries (n := n) (KemSK := KemSK) crypto decode allocation credential reservePeer helper writer
      (.service control reference initial)).run seen =
      (fun outcome => match outcome with | none => (.div, true) | some result => (result, seen)) <$>
        Build.service crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
          credential writer control reference initial := rfl

private theorem lifted_run {A : Type} (work : ServiceM n source P KemSK A)
    (seen : Bool) (before : State n source P KemSK) :
    ((StateT.lift work : StateT Bool (ServiceM n source P KemSK) A).run seen).run before =
      (fun result => ((result.1, seen), result.2)) <$> work.run before := by
  rw [StateT.run_lift, StateT.run_bind]
  simp only [StateT.run_pure, bind_pure_comp]

private theorem hash_query_run (request : registration.HashRequest) (seen : Bool)
    (before : State n source P KemSK) :
    ((queries crypto decode allocation credential reservePeer helper writer (.hash request)).run seen).run before =
      (fun result => ((.Some (RegistrationAuthenticationShared.digestArray result.1), seen), result.2)) <$>
        (responseHash (RegistrationInputs.hashBytes request)).run before := by
  unfold queries
  rw [lifted_run]
  rw [bind_pure_comp]
  simp only [StateT.run_map, Functor.map_map]

private theorem reserve_query_run (seen : Bool) (before : State n source P KemSK) :
    ((queries crypto decode allocation credential reservePeer helper writer .reserve).run seen).run before =
      (fun result => ((result.1, seen), result.2)) <$> (platformWork reservePeer).run before := by
  exact lifted_run (platformWork reservePeer) seen before

private theorem present_query_run (keyId : U64) (seen : Bool) (before : State n source P KemSK) :
    ((queries crypto decode allocation credential reservePeer helper writer (.present keyId)).run seen).run before =
      (fun result => ((result.1, seen), result.2)) <$> (worldWork (effects (.inr (.peerPresent keyId)))).run before := by
  exact lifted_run (worldWork (effects (.inr (.peerPresent keyId)))) seen before

private theorem query_prefix
    (ctxCrypto : Pqxdh.Crypto) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : Spec.Domain) (seen : Bool) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : Spec.Range query × ((Bool × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support
      ((interpreted crypto decode allocation credential reservePeer helper writer true ctxCrypto key world stop direction ordinal
        query).run ((seen, before), ctx))) :
    PrefixInv key result.2.2 result.2.1.2 := by
  rw [interpreted_query_run, support_map] at supported
  obtain ⟨raw, rawSupported, rfl⟩ := supported
  cases query with
  | hash request =>
      rw [hash_query_run] at rawSupported
      simp only [simulateQ_map, StateT.run_map, support_map] at rawSupported
      obtain ⟨next, nextSupported, rfl⟩ := rawSupported
      exact response_hash_prefix true decode ctxCrypto key crypto world stop direction ordinal
        (RegistrationInputs.hashBytes request) before ctx held next nextSupported
  | reserve =>
      rw [reserve_query_run] at rawSupported
      simp only [simulateQ_map, StateT.run_map, support_map] at rawSupported
      obtain ⟨next, nextSupported, rfl⟩ := rawSupported
      exact platform_work_prefix true decode ctxCrypto key crypto world stop direction ordinal
        reservePeer before ctx held next nextSupported
  | present keyId =>
      rw [present_query_run] at rawSupported
      simp only [simulateQ_map, StateT.run_map, support_map] at rawSupported
      obtain ⟨next, nextSupported, rfl⟩ := rawSupported
      exact present_prefix crypto decode ctxCrypto key world stop direction ordinal keyId before ctx held next nextSupported
  | service control reference initial =>
      rw [service_query_run] at rawSupported
      simp only [StateT.run_map, simulateQ_map, support_map] at rawSupported
      obtain ⟨next, nextSupported, rfl⟩ := rawSupported
      exact Build.service_prefix decode ctxCrypto key crypto world stop direction ordinal
        allocation (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer
        control reference initial before ctx held next nextSupported

private theorem program_prefix {A : Type}
    (ctxCrypto : Pqxdh.Crypto) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp Spec A) (seen : Bool) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : ((A × Bool) × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source true decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        (((simulateQ (queries crypto decode allocation credential reservePeer helper writer) work).run seen).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  have reached : (result.1.1.1, ((result.1.1.2, result.1.2), result.2)) ∈ support
      ((simulateQ (interpreted crypto decode allocation credential reservePeer helper writer true ctxCrypto key world stop direction ordinal)
        work).run ((seen, before), ctx)) := by
    rw [interpreted_program_run, support_map]
    exact ⟨result, supported, rfl⟩
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (interpreted crypto decode allocation credential reservePeer helper writer true ctxCrypto key world stop direction ordinal)
    (fun state => PrefixInv key state.2 state.1.2)
    (fun query state held => query_prefix crypto decode allocation credential reservePeer helper writer
      ctxCrypto key world stop direction ordinal query state.1.1 state.1.2 state.2 held)
    work ((seen, before), ctx) held _ reached

private theorem derive_run_fold {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl Spec m) (pending : RegistrationBoundKeySchedule.PublicAd)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    simulateQ impl ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
      (fun request => StateT.lift (Spec.query (.hash request) : OracleComp Spec _)) pending).run before) =
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
        (fun request => StateT.lift (impl (.hash request))) pending).run before := by
  cases outcome : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request <;>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive, outcome,
      StateT.run_lift]

private theorem finished_run_fold {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl Spec m) (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    simulateQ impl ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
      (fun control reference initial => (Spec.query (.service control reference initial) : OracleComp Spec _)) control reference initial).run before) =
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
        (fun control reference initial => impl (.service control reference initial)) control reference initial).run before := by
  simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished, StateT.run_lift]
  simp [StateT.run]

private def occupancy {m : Type → Type} [Monad m] (impl : QueryImpl Spec m)
    (control : pqxdh.ServerState)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (occupied : Bool) :
    StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State m
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Reply (alloc.vec.Vec U8)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
    (fun request => StateT.lift (impl (.hash request))) (StateT.lift (impl .reserve))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
      (fun control reference initial => impl (.service control reference initial))) control lookup occupied

private theorem occupancy_run_fold {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl Spec m) (control : pqxdh.ServerState)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (occupied : Bool)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    simulateQ impl ((occupancy (fun query => (Spec.query query : OracleComp Spec _)) control lookup occupied).run before) =
      (occupancy impl control lookup occupied).run before := by
  cases resumed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error | div =>
      simp [occupancy, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy, resumed]
  | ok value => cases value with
    | Err previous =>
        simp [occupancy, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy, resumed]
    | Ok pending =>
        simp only [occupancy, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy,
          resumed, StateT.run_bind, simulateQ_bind]
        rw [derive_run_fold]
        apply bind_congr
        rintro ⟨hashed, current⟩
        cases hashed with
        | fail error | div => simp
        | ok value => cases value with
          | Err previous => simp
          | Ok initial =>
              simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
              apply bind_congr
              rintro ⟨admitted, current⟩
              cases admitted with
              | false => simp [StateT.run, pure_apply]
              | true => exact finished_run_fold impl control lookup.ready.reference initial current

private def pinStage {m : Type → Type} [Monad m] (impl : QueryImpl Spec m)
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State m
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Reply (alloc.vec.Vec U8)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
    (fun request => StateT.lift (impl (.hash request))) (StateT.lift (impl .reserve))
    (fun keyId => StateT.lift (impl (.present keyId)))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
      (fun control reference initial => impl (.service control reference initial))) control ready application pin

private theorem pin_run_fold {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl Spec m) (control : pqxdh.ServerState)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    simulateQ impl ((pinStage (fun query => (Spec.query query : OracleComp Spec _)) control ready application pin).run before) =
      (pinStage impl control ready application pin).run before := by
  cases pin with
  | fail error | div =>
      simp [pinStage, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin]
  | ok value => cases value with
    | none => simp [pinStage, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin]
    | some pin =>
        cases obtained : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application with
        | fail error | div =>
            simp [pinStage, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, obtained]
        | ok value => cases value with
          | Err previous =>
              simp [pinStage, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, obtained]
          | Ok lookup =>
              simp only [pinStage, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin, obtained]
              split
              · simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_spec_query, simulateQ_pure]
                apply bind_congr
                rintro ⟨occupied, current⟩
                exact occupancy_run_fold impl control lookup occupied current
              · simp

private def frontendCore {m : Type → Type} [Monad m] (impl : QueryImpl Spec m)
    (handle : Nat) (application : Option (Slice U8)) :
    StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State m
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Reply (alloc.vec.Vec U8)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
    (fun request => impl (.hash request)) (fun pin => pure (.ok (.Some pin)))
    (impl .reserve) (fun keyId => impl (.present keyId))
    (fun control reference initial => impl (.service control reference initial)) handle application

private theorem frontend_run_fold {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl Spec m) (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    simulateQ impl ((frontendCore (fun query => (Spec.query query : OracleComp Spec _)) handle application).run before) =
      (frontendCore impl handle application).run before := by
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before with
  | mk ready current =>
      cases ready with
      | none => simp [frontendCore, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run, taken]
      | some ready => cases application with
        | none => simp [frontendCore, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run, taken]
        | some application =>
            simp only [frontendCore, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run, taken]
            simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run, pure_bind]
            exact pin_run_fold impl current.control ready application (.ok (.Some current.pin)) current

private theorem actual_frontend_run (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    (Build.frontend (n := n) (KemSK := KemSK) crypto decode allocation credential reservePeer helper writer handle application).run before =
      (fun finished => ((if finished.2 then none else some finished.1.1), finished.1.2)) <$>
        ((simulateQ (queries (n := n) (KemSK := KemSK) crypto decode allocation credential reservePeer helper writer)
          ((frontendCore (fun query => (Spec.query query : OracleComp Spec _)) handle application).run before)).run false) := by
  rw [frontend_run_fold]
  change (do
    let finished ← ((frontendCore (queries (n := n) (KemSK := KemSK) crypto decode allocation credential reservePeer helper writer)
      handle application).run before).run false
    pure ((if finished.2 then none else some finished.1.1), finished.1.2)) = _
  rw [bind_pure_comp]

/-- The literal complete REAL frontend derives its reached Word/CTX prefix from its actual callbacks and gates, with no caller body or private-bit certificate. -/
theorem frontend_prefix
    (ctxCrypto : Pqxdh.Crypto) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (handle : Nat) (application : Option (Slice U8))
    (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((Option (RustM (Option (U64 × alloc.vec.Vec U8))) ×
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Known.source true decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        (((Build.frontend crypto decode allocation credential reservePeer helper writer handle application).run frontend).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [actual_frontend_run] at supported
  simp only [StateT.run_map, simulateQ_map, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact program_prefix crypto decode allocation credential reservePeer helper writer ctxCrypto key world stop direction ordinal
    ((frontendCore (fun query => (Spec.query query : OracleComp Spec _)) handle application).run frontend)
    false before ctx held raw reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.frontend_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.frontend_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.frontend_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.service_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.response_hash_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_work_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.frontend_prefix includes [
  OracleComp.simulateQ_run_preserves_inv_of_query,
  OracleComp.simulateQ_flattenStateT_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.frontend_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive]
