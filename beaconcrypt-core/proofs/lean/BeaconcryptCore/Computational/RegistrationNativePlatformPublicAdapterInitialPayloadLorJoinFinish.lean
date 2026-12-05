-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish
/-! Join of the Beacon Finish callback for the initial-payload left-or-right bound.

The tracked hidden-game callback `LorJoinOther.tracked` at the Finish query `.inr (.finish index packet)` runs the literal public frontend Finish (`PublicFrontend.finish` inside `PublicFrontend.beacon`): it looks up the Beacon owner at `index`, runs the literal source Finish `BeaconReferenceFinish.finish` on the owner's view and the frontend environment (through the ordinary-owner message preparation `PublicOwners.ordinary` when the owner holds an ordinary scalar), embeds its reference queries with `PublicFrontend.localHandler` and `PublicFrontend.embedLocal`, answers them by the selective-entropy backend `SelectiveEntropyBackend.handler` under the canonical guarded protocol World, and stores the returned owner view and environment. The warm native callback `LorJoinOther.native` (literally `WarmFrontendQueries.native`) answers the same query by `WarmFrontendFinish.native`: the same owner lookup, then `WarmFinishProgram.native` (the phase guards, the warm preparation `WarmFinishProgram.prepared` and the warm continuation `WarmFinishAfter.after`, which contains the terminal abort and the native material completion `WarmNativeFinish.complete`), followed by `WarmFrontendFinish.install`.

`finish_join` proves that the tracked Finish callback followed by the join state map `LorJoinState.pi stop` has exactly the same output distribution as the warm native Finish callback run from the mapped state, for every owner index, every response packet (absent, honest, modified or replayed), every constant private stop flag and every tracked start state. `finish_join_warm` and `finish_join_frontend` restate it with the literal `WarmFrontendQueries.native` and `WarmFrontendFinish.native` on the right, `frontend_finish` is the same join at the level of the restored ordinary-source composition, and `finish_join_absent` spells out the absent-owner branch.

The proof has four exact steps, all private helpers of this module. First, J3's `tracked_program` replaces the selective backend and the full World by the restored ordinary-source composition `FrontendOrdinarySource.actual`, and the platform state is shown to be untouched by the lifted Beacon program. Second, the literal source Finish is invariant, up to the final record-request journal erasure `localView`, under erasing the fine journal of its start environment (`source_frame`, built from `StageFinish.factor` and the existing `RecordJournalFrame` laws for preparation, abort and material opening); this reconciles the tracked start environment with the cleaned one the warm side starts from. Third, the preparation prefix: on every non-demand reference query the warm public dictionary over `WarmPublicLower.preparation` equals the tracked Finish dictionary (by J3's `lower_step`), so `StageFinish.preparation_source` identifies the tracked preparation with `WarmFinishProgram.prepared`. Fourth, the continuation `BeaconContinuation.afterPrepared` against `WarmFinishAfter.after`: its World effects and its material demand are exactly J4a's `server_leaf` answers (`StageLedgerInterpreter.world` on the World view and `WarmNativeService.demand`), which covers root failure, absent preparation, the demand refusal and both material opening branches.

Because the statements are equalities of full output distributions of the whole callback, every branch is covered: an absent owner, an owner that is not awaiting a response (a replayed or out-of-phase Finish), an aborted pending state, authentication failure or rejection of a modified packet, an absent root preparation, the material demand refusal, and the complete honest opening with installation. There is no hypothesis beyond data, no probability bound, no loss term and no cryptographic premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinFinish
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState (TState CState proj pi)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther (tracked native tracked_unfold tracked_program)

private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

variable {n : Nat} {ι KemSK ProviderState : Type} {base : OracleSpec ι}

section Core
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)
    (bwire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)

/-- The ordinary-owner message preparation of the tracked Finish, as a query map (identity when the owner has no ordinary scalar). -/
private noncomputable def ordinaryQuery (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) :
    QueryImpl (RegistrationBeaconReferenceCompiler.Spec n KemSK) (OracleComp (RegistrationBeaconReferenceCompiler.Spec n KemSK)) :=
  fun query => match ordinaryScalar with
    | none => (RegistrationBeaconReferenceCompiler.Spec n KemSK).query query
    | some owned => RegistrationNativePublicOwners.ordinary setup owned query

/-- The tracked Finish dictionary on the reference interface: ordinary preparation, the local Beacon embedding, the public frontend embedding and the restored ordinary-source composition. -/
private noncomputable def handler (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) :
    QueryImpl (RegistrationBeaconReferenceCompiler.Spec n KemSK)
      (StateT (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.View n KemSK ProviderState) ProbComp) :=
  fun query => simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route
      bwire sign seed scalar candidate provider)
    (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
      (simulateQ (RegistrationNativePlatformPublicFrontend.localQuery (n := n) (KemSK := KemSK) false) (ordinaryQuery setup ordinaryScalar query)))

private theorem identity_program {X : Type} (work : OracleComp (RegistrationBeaconReferenceCompiler.Spec n KemSK) X) :
    simulateQ (fun query => ((RegistrationBeaconReferenceCompiler.Spec n KemSK).query query :
      OracleComp (RegistrationBeaconReferenceCompiler.Spec n KemSK) _)) work = work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]

private theorem changed_none {X : Type} (work : OracleComp (RegistrationBeaconReferenceCompiler.Spec n KemSK) X) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider)
      (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
        (simulateQ (RegistrationNativePlatformPublicFrontend.localQuery (n := n) (KemSK := KemSK) false) work)) =
      simulateQ (handler setup wire route seed scalar candidate provider bwire sign none) work := by
  have composed : handler setup wire route seed scalar candidate provider bwire sign none =
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider) ∘ₛ ((RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK)) ∘ₛ
        ((RegistrationNativePlatformPublicFrontend.localQuery (n := n) (KemSK := KemSK) false) ∘ₛ ordinaryQuery setup none)) := rfl
  have unchanged : ordinaryQuery (n := n) (KemSK := KemSK) setup none =
      fun query => ((RegistrationBeaconReferenceCompiler.Spec n KemSK).query query :
        OracleComp (RegistrationBeaconReferenceCompiler.Spec n KemSK) _) := rfl
  rw [composed, unchanged, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, identity_program]

private theorem changed_some (owned : PqxdhJointGapDh.ScalarBytes) {X : Type}
    (work : OracleComp (RegistrationBeaconReferenceCompiler.Spec n KemSK) X) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider)
      (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
        (simulateQ (RegistrationNativePlatformPublicFrontend.localQuery (n := n) (KemSK := KemSK) false)
          (simulateQ (RegistrationNativePublicOwners.ordinary setup owned) work))) =
      simulateQ (handler setup wire route seed scalar candidate provider bwire sign (some owned)) work := by
  have composed : handler setup wire route seed scalar candidate provider bwire sign (some owned) =
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider) ∘ₛ ((RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK)) ∘ₛ
        ((RegistrationNativePlatformPublicFrontend.localQuery (n := n) (KemSK := KemSK) false) ∘ₛ RegistrationNativePublicOwners.ordinary setup owned)) := rfl
  rw [composed, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose]

/-- A lifted local Beacon program leaves the platform state untouched. -/
private theorem lift_run {Platform X : Type} (work : OracleComp (RegistrationBeaconReferenceCompiler.Spec n KemSK) X) (platform : Platform) :
    (simulateQ (RegistrationNativePlatformPublicFrontend.localHandler (n := n) (KemSK := KemSK) (Platform := Platform) false) work).run platform =
      (fun value => (value, platform)) <$> simulateQ (RegistrationNativePlatformPublicFrontend.localQuery (n := n) (KemSK := KemSK) false) work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, RegistrationNativePlatformPublicFrontend.localHandler,
      StateT.run_lift, bind_assoc, pure_bind, ih, map_bind]

/-- Every non-demand reference query: the warm public dictionary over the warm preparation lowering is the tracked Finish dictionary. -/
private theorem prefix_query (key : CtxRomAuth.CtxKey) (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.PrefixSpec n KemSK).Domain) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.native setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider key ∘ₛ
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.preparation setup ordinaryScalar) query =
      RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefixInterpreter
        (handler setup wire route seed scalar candidate provider bwire sign ordinaryScalar) query := by
  have step := fun (frontendQuery : (RegistrationNativePlatformPublicFrontend.Spec n KemSK).Domain)
      (free : ¬ RegistrationNativePlatformPublicMaterialLocal.IsDemand frontendQuery) =>
    funext fun before => RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.lower_step setup wire route seed scalar candidate provider key
      bwire sign frontendQuery free before
  rcases query with ⟨query, excluded⟩
  rcases query with message | ((message | common) | kem)
  · cases ordinaryScalar with
    | none =>
      simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefixInterpreter, handler, ordinaryQuery,
        RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.preparation, simulateQ_spec_query,
        RegistrationNativePlatformPublicFrontend.localQuery, RegistrationNativePlatformPublicFrontend.embedLocal]
      exact step (.inl (.inl (.inl message))) id
    | some owned =>
      cases realized : RegistrationNativeLocalMessage.materialize setup.joint setup.dh owned message with
      | none =>
        simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefixInterpreter, handler, ordinaryQuery,
          RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.preparation, RegistrationNativePublicOwners.ordinary, realized,
          simulateQ_pure]
      | some prepared =>
        simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefixInterpreter, handler, ordinaryQuery,
          RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.preparation, RegistrationNativePublicOwners.ordinary, realized,
          simulateQ_spec_query, RegistrationNativePlatformPublicFrontend.localQuery, RegistrationNativePlatformPublicFrontend.embedLocal]
        exact step (.inl (.inl (.inl prepared))) id
  · exact (excluded trivial).elim
  · cases ordinaryScalar <;>
    simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefixInterpreter, handler, ordinaryQuery,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.preparation, RegistrationNativePublicOwners.ordinary,
      simulateQ_spec_query, RegistrationNativePlatformPublicFrontend.localQuery, RegistrationNativePlatformPublicFrontend.embedLocal] <;>
    exact step (.inl (.inl (.inr (.inl (.inr common))))) id
  · cases ordinaryScalar <;>
    simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefixInterpreter, handler, ordinaryQuery,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.preparation, RegistrationNativePublicOwners.ordinary,
      simulateQ_spec_query, RegistrationNativePlatformPublicFrontend.localQuery] <;>
    rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose] <;>
    apply congrArg (fun implementation => simulateQ implementation (RegistrationNativeKemRouting.route false kem)) <;>
    funext routed <;>
    simp only [QueryImpl.apply_compose, simulateQ_spec_query, RegistrationNativePlatformPublicFrontend.embedLocal] <;>
    exact step (.inl (.inl (.inr (.inr routed)))) id

/-- The literal Finish preparation prefix under the tracked Finish dictionary is the warm native preparation `WarmFinishProgram.prepared`. -/
private theorem prefix_source (key : CtxRomAuth.CtxKey) (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes)
    (mldsa : RegistrationNativeMldsa.Source) (packet : Option registration.ResponsePacket) (current : SelectedOwner mldsa)
    (env : EnvState RegistrationServerRoleBackend.State)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.View n KemSK ProviderState) :
    (simulateQ (handler setup wire route seed scalar candidate provider bwire sign ordinaryScalar)
      (((RegistrationBeaconReferenceCompiler.finishPreparation setup mldsa packet).run current).run env)).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.prepared setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider key ordinaryScalar packet current env).run before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.prepared
  rw [← QueryImpl.simulateQ_compose]
  have joined : (RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.native (n := n) setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider key ∘ₛ
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.preparation (n := n) setup ordinaryScalar) =
      RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefixInterpreter
        (handler (n := n) setup wire route seed scalar candidate provider bwire sign ordinaryScalar) :=
    funext (prefix_query (n := n) setup wire route seed scalar candidate provider bwire sign key ordinaryScalar)
  rw [joined, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.preparation_source]

/-- A World effect of the reference interface under the tracked Finish dictionary is the native source World on the projected World view. -/
private theorem effect_query (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.View n KemSK ProviderState) :
    (simulateQ (handler setup wire route seed scalar candidate provider bwire sign ordinaryScalar)
      (RegistrationBeaconReferenceCompiler.effect query)).run before =
      (fun result => (result.1, (before.1, result.2))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world query).run before.2 := by
  have leaf := RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.server_leaf setup wire route seed scalar candidate provider
    bwire sign (.inr (.inl query)) before
  cases ordinaryScalar <;>
  simp only [RegistrationBeaconReferenceCompiler.effect, simulateQ_spec_query, handler, ordinaryQuery, RegistrationNativePublicOwners.ordinary] <;>
  exact leaf

/-- The material demand of the reference interface under the tracked Finish dictionary is the native material demand. -/
private theorem demand_query (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes)
    (message : RegistrationNativeRelatedFamily.Message)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.View n KemSK ProviderState) :
    (simulateQ (handler setup wire route seed scalar candidate provider bwire sign ordinaryScalar)
      (RegistrationNativePlatformBeaconMaterialInterpreter.demand message)).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand setup (RegistrationNativeWire.ledgerCodec wire) route bwire sign
        seed scalar candidate provider message).run before := by
  have leaf := RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.server_leaf setup wire route seed scalar candidate provider
    bwire sign (.inl message) before
  cases ordinaryScalar <;>
  simp only [RegistrationNativePlatformBeaconMaterialInterpreter.demand, simulateQ_spec_query, handler, ordinaryQuery,
    RegistrationNativePublicOwners.ordinary] <;>
  exact leaf

/-- Every World-effect program of the reference interface under the tracked Finish dictionary is the native source World program on the projected World view. -/
private theorem effect_program (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) {X : Type}
    (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) X)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.View n KemSK ProviderState) :
    (simulateQ (handler setup wire route seed scalar candidate provider bwire sign ordinaryScalar)
      (simulateQ (RegistrationBeaconReferenceCompiler.effect (n := n) (KemSK := KemSK)) work)).run before =
      (fun result => (result.1, (before.1, result.2))) <$>
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world work).run before.2 := by
  rw [← QueryImpl.simulateQ_compose]
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, QueryImpl.apply_compose]
    rw [effect_query setup wire route seed scalar candidate provider bwire sign ordinaryScalar query before, bind_map_left]
    apply bind_congr
    intro result
    exact ih result.1 (before.1, result.2)

private theorem abort_lift {mldsa : RegistrationNativeMldsa.Source} {X : Type} (owner current : SelectedOwner mldsa)
    (reply : X) (env : EnvState RegistrationServerRoleBackend.State) :
    ((RegistrationNativePlatformBeaconMaterialFrontend.abort (RegistrationBeaconReferenceCompiler.effect (n := n) (KemSK := KemSK)) owner *>
        pure reply).run current).run env =
      simulateQ (RegistrationBeaconReferenceCompiler.effect (n := n) (KemSK := KemSK))
        (((RegistrationNativePlatformBeaconMaterialFrontend.abort (QueryImpl.ofLift (PqxdhRecordLiftInterface.EnvEffects n)
          (OracleComp (PqxdhRecordLiftInterface.EnvEffects n))) owner *> pure reply).run current).run env) := by
  simp only [RegistrationNativePlatformBeaconMaterialFrontend.abort, seqRight_eq_bind, StateT.run_lift, StateT.run_map,
    bind_pure_comp, QueryImpl.ofLift, simulateQ_map, simulateQ_spec_query]

private theorem complete_split {m : Type → Type} [Monad m] [LawfulMonad m] {mldsa : RegistrationNativeMldsa.Source}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (environment : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) m)
    (demand : RegistrationNativeRelatedFamily.Message → m (Option (RegistrationNativePairedChoice.Choice n)))
    (owner current : SelectedOwner mldsa) (ready : RegistrationBeaconReferenceRoot.Ready)
    (env : EnvState RegistrationServerRoleBackend.State) :
    ((RegistrationNativePlatformBeaconMaterialFrontend.complete crypto writer environment demand owner ready).run current).run env =
      demand ready.reference >>= fun found =>
        ((RegistrationNativePlatformBeaconMaterialFrontend.complete crypto writer environment (fun _ => pure found) owner ready).run current).run env := by
  simp only [RegistrationNativePlatformBeaconMaterialFrontend.complete, StateT.run_bind, StateT.run_lift, pure_bind, bind_assoc]

private theorem chosen_run {m : Type → Type} [Monad m] {mldsa : RegistrationNativeMldsa.Source}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (environment : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) m)
    (owner current : SelectedOwner mldsa) (ready : RegistrationBeaconReferenceRoot.Ready)
    (choice : RegistrationNativePairedChoice.Choice n) (env : EnvState RegistrationServerRoleBackend.State) :
    ((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer environment owner ready choice).run current).run env =
      simulateQ environment (((RegistrationNativePlatformBeaconMaterialFrontend.program crypto writer owner ready choice).run current).run env) := rfl

/-- A terminal Finish abort under the tracked Finish dictionary is the warm native terminal abort. -/
private theorem terminal_source (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) {mldsa : RegistrationNativeMldsa.Source}
    (owner current : SelectedOwner mldsa) (reply : RustM (Option Pqxdh.Bytes)) (env : EnvState RegistrationServerRoleBackend.State)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.View n KemSK ProviderState) :
    Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.localView id <$>
      (simulateQ (handler setup wire route seed scalar candidate provider bwire sign ordinaryScalar)
        (((RegistrationNativePlatformBeaconMaterialFrontend.abort (RegistrationBeaconReferenceCompiler.effect (n := n) (KemSK := KemSK)) owner *>
          pure reply).run current).run env)).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter.terminal owner current reply env).run before := by
  rw [abort_lift, effect_program]
  simp only [Functor.map_map, RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter.terminal, StateT.run]
  rfl

/-- The post-preparation Finish continuation (every root failure, absent preparation, demand refusal and material opening branch) under the tracked Finish dictionary is the warm native continuation `WarmFinishAfter.after`. -/
private theorem after_source (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) {mldsa : RegistrationNativeMldsa.Source}
    (owner current : SelectedOwner mldsa) (result : RustM (Option RegistrationBeaconReferenceRoot.Ready))
    (env : EnvState RegistrationServerRoleBackend.State)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.View n KemSK ProviderState) :
    Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.localView id <$>
      (simulateQ (handler setup wire route seed scalar candidate provider bwire sign ordinaryScalar)
        (((RegistrationNativePlatformBeaconContinuation.afterPrepared (n := n) (KemSK := KemSK) setup.source bwire.frameWrite owner result).run current).run env)).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter.after setup (RegistrationNativeWire.ledgerCodec wire) route bwire sign
        seed scalar candidate provider owner current result env).run before := by
  have terminal := fun (reply : RustM (Option Pqxdh.Bytes)) =>
    terminal_source setup wire route seed scalar candidate provider bwire sign ordinaryScalar owner current reply env before
  cases result with
  | fail error => exact terminal (.fail error)
  | div => exact terminal .div
  | ok result => cases result with
    | none => exact terminal (.ok none)
    | some ready =>
      simp only [RegistrationNativePlatformBeaconContinuation.afterPrepared, RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishAfter.after]
      rw [complete_split]
      simp only [simulateQ_bind, StateT.run_bind, map_bind]
      rw [demand_query]
      unfold RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeFinish.complete
      apply bind_congr
      rintro ⟨found, reached⟩
      cases found with
      | none =>
        rw [RegistrationNativePlatformBeaconMaterialFrontend.missing, abort_lift, effect_program]
        simp only [Functor.map_map]
        rfl
      | some choice =>
        rw [RegistrationNativePlatformBeaconMaterialFrontend.known]
        simp only [chosen_run, simulateQ_ofLift_eq_self]
        rw [effect_program]
        simp only [Functor.map_map]
        rfl

/-- The record-request journal frame of the literal source Finish: only the fine journal of the start environment is invisible. -/
private theorem source_frame (mldsa : RegistrationNativeMldsa.Source) (packet : Option registration.ResponsePacket) :
    RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.Frame
      (RegistrationNativePlatformBeaconReferenceFinish.finish (n := n) setup bwire mldsa packet) := by
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.factor]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.factored
  apply RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.bind_frame _ _
    RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.get_frame
  intro owner
  cases phase : owner.phase with
  | fresh | freshWithCoins scalar | established completed | aborted control =>
    exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.pure_frame _
  | initSent pending oneTime =>
    simp only
    cases aborted : pending.aborted_state with
    | fail error | div => exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.pure_frame _
    | ok aborted =>
      apply RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.bind_frame _ _
        (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePreparation.preparation_frame setup packet)
      intro result
      cases result with
      | fail error | div =>
        exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.bind_frame _ _
          (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.abort_frame _ owner)
          (fun _ => RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.pure_frame _)
      | ok result => cases result with
        | rejected => exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.pure_frame _
        | finished result => cases result with
          | none =>
            exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.bind_frame _ _
              (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.abort_frame _ owner)
              (fun _ => RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.pure_frame _)
          | some ready =>
            simp only [RegistrationBeaconReferenceCompiler.Preparation.after, RegistrationNativePlatformBeaconContinuation.afterPrepared]
            unfold RegistrationNativePlatformBeaconMaterialFrontend.complete
            apply RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.bind_frame _ _
              (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.external_frame _)
            intro found
            cases found with
            | none =>
              exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.bind_frame _ _
                (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.abort_frame _ owner)
                (fun _ => RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.pure_frame _)
            | some choice =>
              exact RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.chosen_frame _ _ _ owner ready choice

/-- The tracked Finish run, observed through `localView`, is invariant under erasing the fine record-request journal of its start environment. -/
private theorem erase_start (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) (mldsa : RegistrationNativeMldsa.Source)
    (packet : Option registration.ResponsePacket) (current : SelectedOwner mldsa) (env : EnvState RegistrationServerRoleBackend.State)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.View n KemSK ProviderState) :
    Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.localView id <$>
      (simulateQ (handler setup wire route seed scalar candidate provider bwire sign ordinaryScalar)
        (((RegistrationNativePlatformBeaconReferenceFinish.finish (n := n) setup bwire mldsa packet).run current).run env)).run before =
    Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.localView id <$>
      (simulateQ (handler setup wire route seed scalar candidate provider bwire sign ordinaryScalar)
        (((RegistrationNativePlatformBeaconReferenceFinish.finish (n := n) setup bwire mldsa packet).run current).run
          (RegistrationBeaconReferenceNativeRecord.erase env))).run before := by
  have framed := congrArg (fun work => (simulateQ (handler setup wire route seed scalar candidate provider bwire sign ordinaryScalar) work).run before)
    (source_frame setup bwire mldsa packet current env)
  simp only [simulateQ_map, StateT.run_map] at framed
  exact framed

/-- The complete literal source Finish on a selected owner, under the tracked Finish dictionary and observed through `localView`, is the warm native Finish program `WarmFinishProgram.native` on the same owner, environment and view. -/
private theorem finish_source (key : CtxRomAuth.CtxKey) (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes)
    (mldsa : RegistrationNativeMldsa.Source) (packet : Option registration.ResponsePacket) (current : SelectedOwner mldsa)
    (env : EnvState RegistrationServerRoleBackend.State)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.View n KemSK ProviderState) :
    Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.localView id <$>
      (simulateQ (handler setup wire route seed scalar candidate provider bwire sign ordinaryScalar)
        (((RegistrationNativePlatformBeaconReferenceFinish.finish (n := n) setup bwire mldsa packet).run current).run env)).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.native setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider key ordinaryScalar packet current env).run before := by
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.factor]
  cases phase : current.phase with
  | fresh | freshWithCoins scalar | established completed | aborted aborted =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.factored,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.native,
      StateT.run_bind, StateT.run_get, pure_bind, phase, StateT.run_pure, simulateQ_pure, map_pure]
    rfl
  | initSent pending oneTime =>
    cases aborted : pending.aborted_state with
    | fail error | div =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.factored,
        RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.native,
        StateT.run_bind, StateT.run_get, pure_bind, phase, aborted, StateT.run_pure, simulateQ_pure, map_pure]
      rfl
    | ok erased =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.factored,
        RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.native,
        RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishProgram.continued,
        StateT.run_bind, StateT.run_get, pure_bind, phase, aborted, simulateQ_bind, map_bind]
      rw [prefix_source setup wire route seed scalar candidate provider bwire sign key ordinaryScalar mldsa packet current env before]
      apply bind_congr
      rintro ⟨⟨⟨answer, nextOwner⟩, nextEnv⟩, reached⟩
      cases answer with
      | fail error =>
        exact after_source setup wire route seed scalar candidate provider bwire sign ordinaryScalar current nextOwner (.fail error) nextEnv reached
      | div =>
        exact after_source setup wire route seed scalar candidate provider bwire sign ordinaryScalar current nextOwner .div nextEnv reached
      | ok outcome => cases outcome with
        | rejected =>
          simp only [RegistrationBeaconReferenceCompiler.Preparation.after, StateT.run_pure, simulateQ_pure, map_pure, Prod.map_apply]
          rfl
        | finished ready =>
          exact after_source setup wire route seed scalar candidate provider bwire sign ordinaryScalar current nextOwner (.ok ready) nextEnv reached

end Core

section Callback
variable [primitive : AdapterSealPrimitive.Operations] {Platform E : Type}
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)
    (bwire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (checks : Checks) (source : RegistrationNativeMldsa.Source) (selectedOwner selectedAccept : Nat)
    (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))

omit primitive in
private theorem pure_apply {M : Type → Type} [Monad M] {S X : Type} (value : X) (before : S) :
    (pure value : StateT S M X) before = pure (value, before) := rfl

/-- The Finish callback join at the frontend level: the literal public frontend Finish callback under the restored ordinary-source composition, with the record-request journal cleared and the constant stop flag attached, is the warm frontend Finish `WarmFrontendFinish.native` from the cleaned frontend state, for every owner index, packet and state. -/
theorem frontend_finish (key : CtxRomAuth.CtxKey) (index : Nat) (packet : Option registration.ResponsePacket) (stop : Bool)
    (current : RegistrationNativePlatformPublicFrontend.State source Platform)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.View n KemSK ProviderState) :
    (fun y => (y.1.1, (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal (y.1.2, stop), y.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route bwire sign seed scalar candidate provider)
        ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks bwire source sign selectedOwner selectedAccept
          publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.finish index packet))).run current)).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.native setup (RegistrationNativeWire.ledgerCodec wire) route bwire sign seed scalar candidate provider key source
        index packet).run (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal (current, stop), before) := by
  cases found : current.1.beacons[index]? with
  | none =>
    simp only [RegistrationNativePlatformPublicFrontend.handler, RegistrationNativePlatformPublicFrontend.executeLocal,
      RegistrationNativePlatformPublicFrontend.beacon, RegistrationNativePlatformPublicFrontend.finish,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.native, RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal, StateT.run, found,
      pure_apply, map_pure, simulateQ_pure]
    rfl
  | some owner =>
    rcases owner with ⟨ownerView, ownerScalar⟩
    cases ownerScalar with
    | none =>
      have lifted := lift_run (n := n) (KemSK := KemSK) (Platform := Platform)
        (((RegistrationNativePlatformBeaconReferenceFinish.finish setup bwire source packet).run ownerView).run current.1.environment) current.2
      have changed := changed_none setup wire route seed scalar candidate provider bwire sign
        (((RegistrationNativePlatformBeaconReferenceFinish.finish (n := n) setup bwire source packet).run ownerView).run current.1.environment)
      have framed := erase_start setup wire route seed scalar candidate provider bwire sign none source packet ownerView current.1.environment before
      have joined := finish_source setup wire route seed scalar candidate provider bwire sign key none source packet ownerView
        (RegistrationBeaconReferenceNativeRecord.erase current.1.environment) before
      simp only [StateT.run] at lifted changed framed joined
      simp only [RegistrationNativePlatformPublicFrontend.handler, RegistrationNativePlatformPublicFrontend.executeLocal,
        RegistrationNativePlatformPublicFrontend.beacon, RegistrationNativePlatformPublicFrontend.finish,
        RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.native, RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal, StateT.run, found]
      rw [map_apply, lifted]
      simp only [simulateQ_map, map_apply, Functor.map_map]
      rw [changed, ← joined, ← framed]
      simp only [Functor.map_map]
      rfl
    | some owned =>
      have lifted := lift_run (n := n) (KemSK := KemSK) (Platform := Platform)
        (simulateQ (RegistrationNativePublicOwners.ordinary setup owned)
          (((RegistrationNativePlatformBeaconReferenceFinish.finish setup bwire source packet).run ownerView).run current.1.environment)) current.2
      have changed := changed_some setup wire route seed scalar candidate provider bwire sign owned
        (((RegistrationNativePlatformBeaconReferenceFinish.finish (n := n) setup bwire source packet).run ownerView).run current.1.environment)
      have framed := erase_start setup wire route seed scalar candidate provider bwire sign (some owned) source packet ownerView current.1.environment before
      have joined := finish_source setup wire route seed scalar candidate provider bwire sign key (some owned) source packet ownerView
        (RegistrationBeaconReferenceNativeRecord.erase current.1.environment) before
      simp only [StateT.run] at lifted changed framed joined
      simp only [RegistrationNativePlatformPublicFrontend.handler, RegistrationNativePlatformPublicFrontend.executeLocal,
        RegistrationNativePlatformPublicFrontend.beacon, RegistrationNativePlatformPublicFrontend.finish,
        RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.native, RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal, StateT.run, found]
      rw [map_apply, lifted]
      simp only [simulateQ_map, map_apply, Functor.map_map]
      rw [changed, ← joined, ← framed]
      simp only [Functor.map_map]
      rfl

end Callback

section Join
variable {Platform E : Type} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (credential : RegistrationNativeMldsa.Credential source)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)
    (key : CtxRomAuth.CtxKey) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))

/-- The Finish callback join: the tracked Finish callback (literal public frontend Finish over the selective-entropy backend and the guarded World) followed by the join state map is the warm native Finish callback from the mapped state, for every owner index, response packet, stop flag and tracked state. -/
theorem finish_join (index : Nat) (packet : Option registration.ResponsePacket)
    (stop : Bool) (before : TState n KemSK ProviderState Platform source) :
    Prod.map id (pi stop) <$>
      (tracked setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.finish index packet))).run before =
      (native setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.finish index packet))).run (pi stop before) := by
  have hT := tracked_program setup wire route seed scalar candidate provider (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
    (RegistrationNativeMldsa.owned source credential) key
    ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
      source (RegistrationNativeMldsa.owned source credential) selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.finish index packet))).run before.1.1) before.1.2 before.2
  rw [tracked_unfold]
  calc _ = (fun y => (y.1.1, (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal (y.1.2, stop), y.2))) <$>
        ((fun r => (r.1.1, (r.1.2, proj r.2))) <$>
          (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
            ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
              (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider)
              ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks
                (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential) selectedOwner
                selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
                (.inr (.finish index packet))).run before.1.1)).run before.1.2)).run before.2) := by
          simp only [simulateQ_map, StateT.run_map, Functor.map_map]; rfl
    _ = (fun y => (y.1.1, (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal (y.1.2, stop), y.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider)
          ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential) selectedOwner
            selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            (.inr (.finish index packet))).run before.1.1)).run (before.1.2, proj before.2) := by rw [hT]
    _ = _ := frontend_finish setup wire route seed scalar candidate provider (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
          (RegistrationNativeMldsa.owned source credential) checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure
          allocation reserveRegistration reservePeer reserveFrame erased helper writer key index packet stop before.1.1 (before.1.2, proj before.2)

/-- The Finish callback join with the literal warm native dictionary `WarmFrontendQueries.native` on the right. -/
theorem finish_join_warm (index : Nat) (packet : Option registration.ResponsePacket)
    (stop : Bool) (before : TState n KemSK ProviderState Platform source) :
    Prod.map id (pi stop) <$>
      (tracked setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.finish index packet))).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native (n := n) setup (RegistrationNativeWire.ledgerCodec wire) route
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider key
        checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer (.inr (.finish index packet))).run (pi stop before) :=
  finish_join setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer index packet stop before

/-- The Finish callback join with the literal warm frontend Finish `WarmFrontendFinish.native` on the right (the Finish branch of `WarmFrontendQueries.native`). -/
theorem finish_join_frontend (index : Nat) (packet : Option registration.ResponsePacket)
    (stop : Bool) (before : TState n KemSK ProviderState Platform source) :
    Prod.map id (pi stop) <$>
      (tracked setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.finish index packet))).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.native setup (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
        (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider key source index packet).run (pi stop before) :=
  finish_join setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer index packet stop before

include key in
/-- Absent owner: when the tracked frontend holds no Beacon owner at `index`, the tracked Finish callback followed by the join state map returns the default `ok none` and the mapped state, exactly as the warm native Finish does. -/
theorem finish_join_absent (index : Nat) (packet : Option registration.ResponsePacket)
    (stop : Bool) (before : TState n KemSK ProviderState Platform source) (absent : before.1.1.1.beacons[index]? = none) :
    Prod.map id (pi stop) <$>
      (tracked setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.finish index packet))).run before =
      pure (.ok none, pi stop before) := by
  rw [finish_join setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer index packet stop before]
  simp only [native, RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native, RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.native, pi, RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal, StateT.run, absent]
  rfl

end Join

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinFinish.frontend_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinFinish.frontend_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinFinish.finish_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinFinish.finish_join

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinFinish.finish_join_warm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinFinish.finish_join_warm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinFinish.finish_join_frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinFinish.finish_join_frontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinFinish.finish_join_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinFinish.finish_join_absent
