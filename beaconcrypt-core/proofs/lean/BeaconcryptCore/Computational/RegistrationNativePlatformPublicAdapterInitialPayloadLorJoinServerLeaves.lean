-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer
/-! Join of the Server SDK leaves for the initial-payload left-or-right bound.

The tracked Build callback (`PublicFrontend.build`) runs the literal Server SDK controller (`ServerFrontendCompiler.target` over `ServerFrontendProgram.program`) whose queries to the Server frontend dictionary `ServerFrontendCompiler.Spec` are embedded by `PublicFrontend.buildEmbedding` and `PublicFrontend.embedLocal` into the public frontend interface, answered by the selective-entropy backend `SelectiveEntropyBackend.handler` and finally by the canonical guarded protocol World `CborRecordWorldSimulation.guarded`. The warm native Build callback of the Codex stack runs the same controller against the native dictionary `WarmNativeServer.dictionary` (the native material service `WarmNativeService.demand` on material demands, and the restricted World `WarmNativeServer.world` on effects and coins) on the counter-free warm view.

This module proves that the two agree exactly under the state map of the join (`LorJoinState.proj` on the World and the identity on the hidden interpreter state), leaf by leaf and then for whole programs:

* `demand_leaf`: the material demand of the selective backend under the full World equals the native material demand on the projected state; the native demand returns the unmasked choice, so this covers both the successful demand and the demand refusal (`none`) with no restore step.
* `server_leaf` and `server_leaf_tracked`: every leaf of `ServerFrontendCompiler.Spec` (material demand; environment coins; every World capability, namely peer occupancy, owner presence, owner append and advance, Server installation with its occupied or exhausted refusal, Beacon installation and the cache hash used by the authentication pin; and the public coins used by reservation, signing and the platform writer) answers identically, first against the restored ordinary-source composition and then against the guarded World itself. `demand_leaf_tracked` and `world_leaf_tracked` restate the two halves of the dictionary separately.
* `server_program`, `server_program_tracked` and `evaluate_tracked`: the same holds for every program over the dictionary and for every stateful Server frontend computation, against `WarmNativeServer.evaluateNative` with an arbitrary constant private stop flag.
* `target_leaf` and its instances `pin_leaf`, `reserve_leaf`, `present_leaf` and `service_leaf`: every request of the Server SDK controller (authentication pin, reservation, occupancy, and the material service with its refusal, signing and installation branches) under the tracked embedding equals the native controller leaf `WarmNativeServer.target`; `program_tracked` extends this to every adaptive controller program, which is the form the Build callback join consumes.

Every statement is an exact equality of full output distributions on the literal source definitions. All branches of every leaf, including refusals and capacity exhaustion, are therefore covered. There is no hypothesis beyond data, no probability bound, no loss term and no cryptographic premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState (proj)

private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

variable {n : Nat} {ι KemSK ProviderState : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)
    (bwire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)

/-- The material-demand leaf: the selective-backend demand under the full tracked World is the native material demand on the projected state. -/
theorem demand_leaf (key : CtxRomAuth.CtxKey) (message : RegistrationNativeRelatedFamily.Message)
    (hidden : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun r => (r.1.1, (r.1.2, proj r.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
        ((RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider
          (.inl (.inl (.inr (.inl (.inl message)))))).run hidden)).run world =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand setup (RegistrationNativeWire.ledgerCodec wire) route bwire sign
        seed scalar candidate provider message).run (hidden, proj world) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.backend_step setup wire route seed scalar candidate provider bwire sign key]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.actualDemand,
    RegistrationNativePlatformSelectiveEntropyBackend.handler, RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer.view,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.restore, StateT.run, Functor.map_map]
  rfl

/-- Every leaf of the Server frontend dictionary, embedded into the public frontend and answered by the restored ordinary-source composition, is the native dictionary leaf. -/
theorem server_leaf (query : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.View n KemSK ProviderState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider)
      (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
        (RegistrationNativePlatformPublicFrontend.buildEmbedding query))).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.dictionary setup (RegistrationNativeWire.ledgerCodec wire) route bwire sign
        seed scalar candidate provider query).run before := by
  rcases query with message | (effect | coin)
  all_goals simp only [RegistrationNativePlatformPublicFrontend.buildEmbedding, RegistrationNativePlatformPublicFrontend.localQuery,
    RegistrationNativePlatformPublicFrontend.effect, RegistrationNativePlatformPublicFrontend.localCoin,
    RegistrationNativePlatformPublicFrontend.embedLocal, RegistrationNativePlatformPublicFrontend.publicCoin, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.dictionary,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.world,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.realEffects,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.actualDemand,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual, RegistrationNativePlatformSelectiveEntropyBackend.handler,
    RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer.view,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.restore, StateT.run, Functor.map_map]
  case inl => rfl
  case inr.inl =>
    have h := RegistrationNativeHiddenInterpreter.effect_query setup bwire sign seed scalar provider effect before.1.1
    simp only [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSelectiveHiddenInterpreter.onBase,
      StateT.run] at h ⊢
    rw [h]
    simp only [simulateQ_map, PqxdhRecordLiftInterface.effectLift, simulateQ_spec_query, CborRecordWorldSimulation.guarded,
      CborRecordWorldClient.refusal, PqxdhRecordLiftWorld.handler, map_apply, Functor.map_map]
    rfl
  case inr.inr =>
    simp only [StateT.lift, bind_pure_comp, simulateQ_map, PqxdhRecordLiftInterface.coinLift, simulateQ_spec_query,
      CborRecordWorldSimulation.guarded, CborRecordWorldClient.refusal, PqxdhRecordLiftWorld.handler, map_apply, Functor.map_map]
    rfl

/-- Every leaf of the Server frontend dictionary under the tracked embedding, the selective backend and the full guarded World projects to the native dictionary leaf on the projected state. -/
theorem server_leaf_tracked (key : CtxRomAuth.CtxKey) (query : (RegistrationNativePlatformServerFrontendCompiler.Spec n).Domain)
    (hidden : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun r => (r.1.1, (r.1.2, proj r.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
        ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider)
          (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
            (RegistrationNativePlatformPublicFrontend.buildEmbedding query))).run hidden)).run world =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.dictionary setup (RegistrationNativeWire.ledgerCodec wire) route bwire sign
        seed scalar candidate provider query).run (hidden, proj world) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.tracked_program setup wire route seed scalar candidate provider bwire sign key]
  exact server_leaf setup wire route seed scalar candidate provider bwire sign query (hidden, proj world)

/-- The material-demand leaf of the Server frontend dictionary under the tracked embedding is the native material demand. -/
theorem demand_leaf_tracked (key : CtxRomAuth.CtxKey) (message : RegistrationNativeRelatedFamily.Message)
    (hidden : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun r => (r.1.1, (r.1.2, proj r.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
        ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider)
          (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
            (RegistrationNativePlatformPublicFrontend.buildEmbedding (.inl message)))).run hidden)).run world =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand setup (RegistrationNativeWire.ledgerCodec wire) route bwire sign
        seed scalar candidate provider message).run (hidden, proj world) :=
  server_leaf_tracked setup wire route seed scalar candidate provider bwire sign key (.inl message) hidden world

/-- The effect and coin leaves of the Server frontend dictionary (every World capability, environment coins and public coins) under the tracked embedding are the native restricted World leaves. -/
theorem world_leaf_tracked (key : CtxRomAuth.CtxKey) (query : (RegistrationNativePlatformEffectCompiler.Spec n).Domain)
    (hidden : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun r => (r.1.1, (r.1.2, proj r.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
        ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider)
          (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
            (RegistrationNativePlatformPublicFrontend.buildEmbedding (.inr query)))).run hidden)).run world =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.world (KemSK := KemSK) (ProviderState := ProviderState) query).run
        (hidden, proj world) :=
  server_leaf_tracked setup wire route seed scalar candidate provider bwire sign key (.inr query) hidden world

/-- Every program over the Server frontend dictionary, embedded and answered by the restored ordinary-source composition, is the program under the native dictionary. -/
theorem server_program {X : Type} (work : OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n) X)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.View n KemSK ProviderState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider)
      (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
        (simulateQ RegistrationNativePlatformPublicFrontend.buildEmbedding work))).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.dictionary setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider) work).run before := by
  have composed : ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider) ∘ₛ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))) ∘ₛ
      RegistrationNativePlatformPublicFrontend.buildEmbedding =
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.dictionary setup (RegistrationNativeWire.ledgerCodec wire) route bwire sign
        seed scalar candidate provider := by
    funext query current
    simp only [QueryImpl.apply_compose, QueryImpl.simulateQ_compose]
    exact server_leaf setup wire route seed scalar candidate provider bwire sign query current
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose, composed]

/-- Every program over the Server frontend dictionary under the tracked embedding, the selective backend and the full guarded World projects to the program under the native dictionary. -/
theorem server_program_tracked (key : CtxRomAuth.CtxKey) {X : Type} (work : OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n) X)
    (hidden : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun r => (r.1.1, (r.1.2, proj r.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
        ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider)
          (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
            (simulateQ RegistrationNativePlatformPublicFrontend.buildEmbedding work))).run hidden)).run world =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.dictionary setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider) work).run (hidden, proj world) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.tracked_program setup wire route seed scalar candidate provider bwire sign key]
  exact server_program setup wire route seed scalar candidate provider bwire sign work (hidden, proj world)

/-- Every stateful Server frontend computation under the tracked embedding, the selective backend and the full guarded World projects to its native evaluation `WarmNativeServer.evaluateNative`, for any constant private stop flag. -/
theorem evaluate_tracked (key : CtxRomAuth.CtxKey) {P X : Type}
    (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n)) X)
    (current : PublicState P) (stop : Bool)
    (hidden : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun r => (r.1.1.1, ((r.1.1.2, stop), (r.1.2, proj r.2)))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
        ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider)
          (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
            (simulateQ RegistrationNativePlatformPublicFrontend.buildEmbedding (work.run current)))).run hidden)).run world =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.evaluateNative setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider work).run ((current, stop), (hidden, proj world)) := by
  have h := congrArg (Functor.map (fun r : (X × PublicState P) × RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.View n KemSK ProviderState =>
      (r.1.1, ((r.1.2, stop), r.2))))
    (server_program_tracked setup wire route seed scalar candidate provider bwire sign key (work.run current) hidden world)
  simp only [Functor.map_map] at h
  exact h

variable [primitive : AdapterSealPrimitive.Operations] {P E : Type}
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool)

/-- Every request of the Server SDK controller (authentication pin, reservation, occupancy and the material service with its refusal, signing and installation branches), compiled by the literal source compiler and run under the tracked embedding, the selective backend and the full guarded World, projects to the native controller leaf. -/
theorem target_leaf (key : CtxRomAuth.CtxKey) (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (current : PublicState P) (stop : Bool)
    (hidden : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun r => (r.1.1.1, ((r.1.1.2, stop), (r.1.2, proj r.2)))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
        ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider)
          (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
            (simulateQ RegistrationNativePlatformPublicFrontend.buildEmbedding
              ((RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve
                query).run current)))).run hidden)).run world =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target setup (RegistrationNativeWire.ledgerCodec wire) route bwire sign
        seed scalar candidate provider keyView failure allocation erased helper writer reserve query).run ((current, stop), (hidden, proj world)) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target_source]
  exact evaluate_tracked setup wire route seed scalar candidate provider bwire sign key _ current stop hidden world

/-- The authentication-pin leaf of the Server SDK controller under the tracked embedding is the native pin leaf. -/
theorem pin_leaf (key : CtxRomAuth.CtxKey) (pin : session.ServerAuthenticationPin)
    (current : PublicState P) (stop : Bool)
    (hidden : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun r => (r.1.1.1, ((r.1.1.2, stop), (r.1.2, proj r.2)))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
        ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider)
          (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
            (simulateQ RegistrationNativePlatformPublicFrontend.buildEmbedding
              ((RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve
                (.pin pin)).run current)))).run hidden)).run world =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target setup (RegistrationNativeWire.ledgerCodec wire) route bwire sign
        seed scalar candidate provider keyView failure allocation erased helper writer reserve (.pin pin)).run ((current, stop), (hidden, proj world)) :=
  target_leaf setup wire route seed scalar candidate provider bwire sign keyView failure allocation erased helper writer reserve key (.pin pin)
    current stop hidden world

/-- The reservation leaf of the Server SDK controller (including the refused reservation) under the tracked embedding is the native reservation leaf. -/
theorem reserve_leaf (key : CtxRomAuth.CtxKey)
    (current : PublicState P) (stop : Bool)
    (hidden : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun r => (r.1.1.1, ((r.1.1.2, stop), (r.1.2, proj r.2)))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
        ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider)
          (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
            (simulateQ RegistrationNativePlatformPublicFrontend.buildEmbedding
              ((RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve
                .reserve).run current)))).run hidden)).run world =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target setup (RegistrationNativeWire.ledgerCodec wire) route bwire sign
        seed scalar candidate provider keyView failure allocation erased helper writer reserve .reserve).run ((current, stop), (hidden, proj world)) :=
  target_leaf setup wire route seed scalar candidate provider bwire sign keyView failure allocation erased helper writer reserve key .reserve
    current stop hidden world

/-- The occupancy leaf of the Server SDK controller (the World peer-presence capability) under the tracked embedding is the native occupancy leaf. -/
theorem present_leaf (key : CtxRomAuth.CtxKey) (keyId : U64)
    (current : PublicState P) (stop : Bool)
    (hidden : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun r => (r.1.1.1, ((r.1.1.2, stop), (r.1.2, proj r.2)))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
        ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider)
          (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
            (simulateQ RegistrationNativePlatformPublicFrontend.buildEmbedding
              ((RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve
                (.present keyId)).run current)))).run hidden)).run world =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target setup (RegistrationNativeWire.ledgerCodec wire) route bwire sign
        seed scalar candidate provider keyView failure allocation erased helper writer reserve (.present keyId)).run
        ((current, stop), (hidden, proj world)) :=
  target_leaf setup wire route seed scalar candidate provider bwire sign keyView failure allocation erased helper writer reserve key (.present keyId)
    current stop hidden world

/-- The material service leaf of the Server SDK controller (the material demand with its refusal, then signing, the platform writer and Server installation with its occupied or exhausted refusal) under the tracked embedding is the native service leaf. -/
theorem service_leaf (key : CtxRomAuth.CtxKey) (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : RegistrationNativeRelatedFamily.Message) (current : PublicState P) (stop : Bool)
    (hidden : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun r => (r.1.1.1, ((r.1.1.2, stop), (r.1.2, proj r.2)))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
        ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider)
          (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
            (simulateQ RegistrationNativePlatformPublicFrontend.buildEmbedding
              ((RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve
                (.service control initial message)).run current)))).run hidden)).run world =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target setup (RegistrationNativeWire.ledgerCodec wire) route bwire sign
        seed scalar candidate provider keyView failure allocation erased helper writer reserve (.service control initial message)).run
        ((current, stop), (hidden, proj world)) :=
  target_leaf setup wire route seed scalar candidate provider bwire sign keyView failure allocation erased helper writer reserve key
    (.service control initial message) current stop hidden world

/-- Every adaptive Server SDK controller program, compiled by the literal source compiler and run under the tracked embedding, the selective backend and the full guarded World, projects to the program under the native controller. -/
theorem program_tracked (key : CtxRomAuth.CtxKey) {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (current : PublicState P) (stop : Bool)
    (hidden : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun r => (r.1.1.1, ((r.1.1.2, stop), (r.1.2, proj r.2)))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
        ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider)
          (simulateQ (RegistrationNativePlatformPublicFrontend.embedLocal (n := n) (KemSK := KemSK))
            (simulateQ RegistrationNativePlatformPublicFrontend.buildEmbedding
              ((simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer
                reserve) work).run current)))).run hidden)).run world =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve) work).run
        ((current, stop), (hidden, proj world)) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.program_source]
  exact evaluate_tracked setup wire route seed scalar candidate provider bwire sign key _ current stop hidden world

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.demand_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.demand_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.server_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.server_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.server_leaf_tracked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.server_leaf_tracked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.demand_leaf_tracked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.demand_leaf_tracked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.world_leaf_tracked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.world_leaf_tracked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.server_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.server_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.server_program_tracked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.server_program_tracked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.evaluate_tracked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.evaluate_tracked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.target_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.target_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.pin_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.pin_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.reserve_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.reserve_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.present_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.present_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.service_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.service_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.program_tracked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.program_tracked
