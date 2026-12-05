-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld
/-! Join of the non-material callbacks for the initial-payload left-or-right bound.

The hidden game normal form runs the literal selective-entropy handler (`SelectiveEntropyExecution.handler`) under the canonical guarded protocol World (`CborRecordWorldSimulation.guarded`). `tracked` is that callback with the World flattened into the tracked state `LorJoinState.TState`. `native` is the key-free warm native dictionary `WarmFrontendQueries.native` from which the CTX client of `WarmNetworkSource.network_source` is built, instantiated with the same parameters (`native_eq`).

`other_join` proves, for every typed callback that is not material (every callback except Build and Finish: the uniform-sampling query, Create, Bundle, Accept, HMAC, hash, and the Server and Beacon send and raw-receive callbacks, on all of their success and refusal branches), that the tracked callback followed by the state map `LorJoinState.pi stop` has exactly the same output distribution as the warm native callback run from the mapped state. The only hypothesis is the decidable constructor condition `¬ IsMaterial query`; there is no probability bound, no loss term and no cryptographic premise.

The proof goes through four exact steps, each stated as a reusable lemma for the later Build and Finish joins. `tracked_unfold` exposes the public frontend program under the selective-entropy backend (`SelectiveEntropyBackend.handler`). `counters` shows that the counter-free image of a guarded World run does not read the analysis counters; with the generic projection lemma `nested` this gives `backend_step` and `tracked_program`, the restored ordinary-source composition (`FrontendOrdinarySource.actual`). The Codex nonmaterial journal frame (`RecordJournalFrameNonmaterial.nonmaterial_source`) removes the write-only record-request journal. `lower_step` and `lower_program` identify the restored composition with the warm lowering under the warm public dictionary on programs with no material demand; the zero demand bound of a non-material callback is the existing `PublicMaterialCaps.handler_bound`. Finally `native_other` shows that on non-material callbacks the warm native dictionary is the cleaned unchanged-callback source `WarmOtherSource.native`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (WorldSpec)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState (TState CState proj pi)

private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- Generic nested-simulation projection: a projection of the outer state commutes with every inner callback. -/
private theorem nested {ι : Type} {spec : OracleSpec ι} {κ : Type} {W : OracleSpec κ} {S T V A : Type}
    (impl : QueryImpl spec (StateT S (OracleComp W))) (world : QueryImpl W (StateT T ProbComp))
    (proj : T → V) (target : QueryImpl spec (StateT (S × V) ProbComp))
    (step : ∀ query s t, (fun r => (r.1.1, (r.1.2, proj r.2))) <$> (simulateQ world ((impl query).run s)).run t =
      (target query).run (s, proj t))
    (work : OracleComp spec A) (s : S) (t : T) :
    (fun r => (r.1.1, (r.1.2, proj r.2))) <$> (simulateQ world ((simulateQ impl work).run s)).run t =
      (simulateQ target work).run (s, proj t) := by
  induction work using OracleComp.inductionOn generalizing s t with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [← step query s t, bind_map_left]
    apply bind_congr
    intro r
    exact ih r.1.1 r.1.2 r.2

variable {n : Nat} {ι KemSK : Type} {base : OracleSpec ι}

/-- Counter independence of the canonical guarded World: the (erase, cache) image of a World run depends only on the (erase, cache) image of its start World. -/
theorem counters {A : Type} (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (key : CtxRomAuth.CtxKey) (job : OracleComp (WorldSpec n) A) (world : PqxdhRecordLiftWorld.State n) :
    (fun r : A × PqxdhRecordLiftWorld.State n =>
        (r.1, (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase r.2, r.2.primitive.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route) job).run world =
    (fun r : A × PqxdhRecordLiftWorld.State n =>
        (r.1, (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase r.2, r.2.primitive.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route) job).run
        (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.restore
          (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase world) world.primitive.2) := by
  have here := RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client_source setup (RegistrationNativeWire.ledgerCodec wire)
    key RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode route job world AdaptiveCtxDynamicKnownKeys.initialSource
  have there := RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client_source setup (RegistrationNativeWire.ledgerCodec wire)
    key RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode route job
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.restore
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase world) world.primitive.2) AdaptiveCtxDynamicKnownKeys.initialSource
  rw [here, there]
  rfl


/-- Exactly the Build and Finish callbacks are material, so a callback that is not material lies in the nonmaterial journal frame. -/
theorem nonmaterial_of_ordinary (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (ordinary : ¬ RegistrationNativePublicCaps.IsMaterial query) :
    RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.Nonmaterial query := by
  rcases query with coin | command
  · trivial
  · cases command <;> first | exact (ordinary trivial).elim | trivial

variable {ProviderState Platform E : Type} [primitive : AdapterSealPrimitive.Operations]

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

/-- The tracked hidden-game callback: the literal selective-entropy handler under the canonical guarded World, with the World flattened into the state. -/
noncomputable def tracked : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT (TState n KemSK ProviderState Platform source) ProbComp) :=
  fun query before => (fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
      ((RegistrationNativePlatformSelectiveEntropyExecution.handler setup checks wire source credential seed scalar candidate provider
        selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1)).run before.2

/-- The warm native dictionary `WarmFrontendQueries.native`, instantiated from the tracked parameters. -/
noncomputable def native : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT (CState n KemSK ProviderState Platform source) ProbComp) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup (RegistrationNativeWire.ledgerCodec wire) route
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider key
    checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer


/-- A tracked callback unfolds to the public frontend program under the selective backend and the guarded World. -/
theorem tracked_unfold (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : TState n KemSK ProviderState Platform source) :
    (tracked setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
    (fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
      ((fun r => (r.1.1, (r.1.2, r.2))) <$>
        (simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
          (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider)
          ((RegistrationNativePlatformPublicFrontend.handler setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source
            (RegistrationNativeMldsa.owned source credential) selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
            reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1.1)).run before.1.2)).run before.2 := rfl


section Backend
variable (bwire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)

omit primitive in
/-- One selective-backend callback under the full tracked World projects to the per-query restored World callback. -/
theorem backend_step (key : CtxRomAuth.CtxKey) (query : (RegistrationNativePlatformPublicFrontend.Spec n KemSK).Domain)
    (hidden : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun r => (r.1.1, (r.1.2, proj r.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
        ((RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider query).run hidden)).run world =
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider query).run (hidden, proj world) := by
  have h := counters setup wire route key
    ((RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider query).run hidden) world
  have h2 := congrArg (Functor.map (fun p => (p.1.1, (p.1.2, p.2)))) h
  simp only [Functor.map_map] at h2
  exact h2

omit primitive in
/-- Every frontend program under the selective backend and the full tracked World projects to the restored ordinary-source composition. -/
theorem tracked_program (key : CtxRomAuth.CtxKey) {X : Type} (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) X)
    (hidden : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState) (world : PqxdhRecordLiftWorld.State n) :
    (fun r => (r.1.1, (r.1.2, proj r.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
        ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup bwire sign seed scalar candidate provider) work).run hidden)).run world =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider) work).run (hidden, proj world) :=
  nested _ _ proj _ (backend_step setup wire route seed scalar candidate provider bwire sign key) work hidden world

omit primitive in
/-- The warm lowering under the warm public dictionary agrees with the restored ordinary-source composition on every leaf that is not a material demand. -/
theorem lower_step (query : (RegistrationNativePlatformPublicFrontend.Spec n KemSK).Domain)
    (free : ¬ RegistrationNativePlatformPublicMaterialLocal.IsDemand query)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.View n KemSK ProviderState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.native setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.lower query)).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider query).run before := by
  rcases query with ((message | ((message | common) | kem)) | record) | coin
  case inl.inl.inr.inl.inl => exact (free trivial).elim
  all_goals simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.lower, RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.original,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.backend, RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.world, PqxdhRecordLiftInterface.coinLift,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.native, RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.actual,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.embedding, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world,
      RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual, RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual, RegistrationNativePlatformPublicAdapterInitialPayloadWarmWorldJournal.actual,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.actual, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual,
      RegistrationNativePlatformSelectiveEntropyBackend.handler, RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer.view,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.restore, StateT.run, StateT.lift, bind_pure_comp, simulateQ_map,
      Functor.map_map, Prod.map, id_eq]
  case inr => simp only [map_apply, Functor.map_map, Prod.map, id_eq]; rfl
  all_goals rfl

omit primitive in
/-- On frontend programs with no material demand, the warm lowering under the warm public dictionary equals the restored ordinary-source composition. -/
theorem lower_program {X : Type} (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) X)
    (bounded : work.IsQueryBoundP (RegistrationNativePlatformPublicMaterialLocal.IsDemand (n := n) (KemSK := KemSK)) 0)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.View n KemSK ProviderState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.native setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.lower work)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route
        bwire sign seed scalar candidate provider) work).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    have free := bounded.1.resolve_right (Nat.not_lt_zero _)
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [lower_step setup wire route seed scalar candidate provider key bwire sign query free before]
    apply bind_congr
    intro result
    exact ih result.1 (by simpa only [ite_eq_right free] using bounded.2 result.1) result.2

end Backend

/-- The `pi`-join for every callback in the nonmaterial journal frame, against the cleaned unchanged-callback source `WarmOtherSource.native`. -/
theorem other_join_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (nonmaterial : RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.Nonmaterial query) (ordinary : ¬ RegistrationNativePublicCaps.IsMaterial query)
    (stop : Bool) (before : TState n KemSK ProviderState Platform source) :
    Prod.map id (pi stop) <$>
      (tracked setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.cleanResult source) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.native setup (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider key
          checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame
          erased helper writer query).run (pi stop before) := by
  have hT := tracked_program setup wire route seed scalar candidate provider (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) key ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential) selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1.1) before.1.2 before.2
  have hJ := RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameNonmaterial.nonmaterial_source (n := n) (KemSK := KemSK) setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential)
    selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    query nonmaterial before.1.1
  have hB := RegistrationNativePlatformPublicMaterialCaps.handler_bound (n := n) (KemSK := KemSK) setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential)
    selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    query (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.project before.1.1)
  have hL := lower_program setup wire route seed scalar candidate provider key (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential) selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.project before.1.1))
    (by simp only [ordinary, ↓reduceIte] at hB; exact hB) (before.1.2, proj before.2)
  rw [tracked_unfold]
  calc _ = (fun y => (y.1.1, (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal (y.1.2, stop), y.2))) <$>
        ((fun r => (r.1.1, (r.1.2, proj r.2))) <$> (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route) ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider) ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential) selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1.1)).run before.1.2)).run before.2) := by
          simp only [simulateQ_map, StateT.run_map, Functor.map_map]; rfl
    _ = (fun y => (y.1.1, (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal (y.1.2, stop), y.2))) <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider) ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential) selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1.1)).run (before.1.2, proj before.2) := by rw [hT]
    _ = (fun y => (y.1.1, ((y.1.2, stop), y.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider) (Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.project <$> ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential) selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1.1))).run (before.1.2, proj before.2) := by
          simp only [simulateQ_map, StateT.run_map, Functor.map_map]; rfl
    _ = (fun y => (y.1.1, ((y.1.2, stop), y.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider) (Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.project <$> ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential) selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.project before.1.1)))).run (before.1.2, proj before.2) := by rw [hJ]
    _ = (fun y => (y.1.1, (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal (y.1.2, stop), y.2))) <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider) ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential) selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.project before.1.1))).run (before.1.2, proj before.2) := by
          simp only [simulateQ_map, StateT.run_map, Functor.map_map]; rfl
    _ = (fun y => (y.1.1, (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal (y.1.2, stop), y.2))) <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.native setup (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider key) (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.lower ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential) selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.project before.1.1)))).run (before.1.2, proj before.2) := by
          rw [hL]
    _ = _ := by
          simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.cleanResult,
            RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.native, pi, StateT.run, Functor.map_map]
          rfl

/-- `native` is literally the warm native dictionary `WarmFrontendQueries.native` at the tracked parameters. -/
theorem native_eq :
    native (n := n) setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer =
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native (n := n) setup (RegistrationNativeWire.ledgerCodec wire) route
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider key
        checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer := rfl

/-- On every callback that is not material, the warm native dictionary is the cleaned unchanged-callback source `WarmOtherSource.native`. -/
theorem native_other (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (ordinary : ¬ RegistrationNativePublicCaps.IsMaterial query) (before : CState n KemSK ProviderState Platform source) :
    (native setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.cleanResult source) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.native setup (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider key
          checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame
          erased helper writer query).run before := by
  rcases query with coin | command
  · rfl
  · cases command <;> first | exact (ordinary trivial).elim | rfl

/-- The non-material join: for every typed callback other than Build and Finish, on all of its branches, the tracked hidden-game callback followed by `pi stop` equals the warm native callback run from the mapped state. -/
theorem other_join (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (ordinary : ¬ RegistrationNativePublicCaps.IsMaterial query)
    (stop : Bool) (before : TState n KemSK ProviderState Platform source) :
    Prod.map id (pi stop) <$>
      (tracked setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
      (native setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query).run (pi stop before) := by
  rw [native_other setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query ordinary]
  exact other_join_source setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query
    (nonmaterial_of_ordinary query ordinary) ordinary stop before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.counters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.counters

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.nonmaterial_of_ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.nonmaterial_of_ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.tracked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.tracked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.tracked_unfold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.tracked_unfold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.backend_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.backend_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.tracked_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.tracked_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.lower_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.lower_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.lower_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.lower_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.other_join_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.other_join_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.native_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.native_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.native_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.native_other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.other_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.other_join
