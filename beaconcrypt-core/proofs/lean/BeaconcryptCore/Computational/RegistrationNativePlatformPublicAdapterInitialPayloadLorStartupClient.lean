-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame
import BeaconcryptCore.Computational.RegistrationNativeHiddenStartup
/-! Startup of the initial-payload left-or-right bound as a key-free CTX client.

The hidden game starts with the effectful native startup `RegistrationNativeHiddenStartup.start` under the guarded World (`tracked`): the literal Server constructor and ML-DSA key generation draws, the installation of the public Server in the World, and the hash of the actual ML-DSA public pin. `client` compiles exactly this World program, from the counter-free initial World, through the existing key-free World compiler `InitialPayloadStaticWorld.client` into a client of the one-key CTX interface `AdaptiveCtxDynamicKnownKeys.Spec`. The client holds no CTX key and no hash cache; every startup coin and the pin hash are forwarded to the CTX challenger, so the challenger owns the startup hash cache.

`startup_source` shows that the client, interpreted by the unfiltered nonce-instrumented component `InitialPayloadNonceSource.component decode crypto key` from `AdaptiveCtxDynamicKnownKeys.initialSource`, has exactly the law of the tracked startup: the same startup result, the same counter-free reached World, and a component state that equals `InitialPayloadLorJoinState.initialComponent reached` (the initial source carrying the reached hash cache) up to the public hash-input instrumentation `InitialPayloadComponentPublicFrame.erase`. This instrumentation is the only difference: the pin hash is a public hash on the selected route, which the component records in its public-input history. `startup_component` states the same agreement on every supported outcome, and `client_cache` is the plain-source form of the law. The difference is invisible later: `startup_state` shows that the post-startup component may replace `initialComponent reached` in the start state of `InitialPayloadLorJoinState.startup_state`, because the warm backend embedding erases the instrumentation, and `component_erase` shows that the key-free CTX client of the attacker phase has the same network observation from any two start components that agree after the erasure. In particular, started from the actual post-startup component it behaves as when started from `initialComponent reached`, the start state of `InitialPayloadLorJoinState.network_start` and `InitialPayloadLorJoin.stage_ctx`.

The startup issues no selected seal, raw opening or known-key call (`private_free`), so the unfiltered component and the plain source `sourceImpl true` agree on it, and so do the unfiltered and checked nonce instrumentations (`component_client`, `checked_client`). It issues at most one query on the challenger's hash route (`startup_hashes`). `hidden_split` splits a G3 hidden run of the startup followed by any continuation at the end of `tracked`. All statements are exact equalities or bounds without loss terms. Their only premises are the two existing configuration resources of `WarmNetworkSource.network_source` in `component_erase`, and the component agreement in `startup_state` and `component_erase`, which `startup_source` and `startup_component` discharge for the actual startup. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhRecordLiftInterface (WorldSpec)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState (initialComponent)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
open AdaptiveCtxDynamicKnownKeys (SourceState sourceImpl initialSource)
open RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame (erase)

variable {n : Nat} {ι KemSK : Type} {base : OracleSpec ι}

/-- Startup result carried by the CTX client: the optional started Server and the counter-free reached World. -/
abbrev Result (n : Nat) (source : RegistrationNativeMldsa.Source) :=
  Option (RegistrationNativeHiddenStartup.Started source) × RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n

private def hashQuery : (WorldSpec n).Domain → Bool
  | .inr (.inl (.inr (.hash _))) => true
  | _ => false

private def startupQuery : (WorldSpec n).Domain → Bool
  | .inl _ => true
  | .inr (.inl (.inl _)) => true
  | .inr (.inl (.inr (.hash _))) => true
  | _ => false

/-- Query-bound transport through a stateful simulation, for programs that issue only `allowed` queries. -/
private theorem restricted_bound {ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {σ α : Type}
    {p allowed : ι → Prop} [DecidablePred p] [DecidablePred allowed] {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} {oa : OracleComp spec α} {k : Nat}
    (bounded : oa.IsQueryBoundP p k) (restricted : oa.IsQueryBoundP (fun t => ¬ allowed t) 0)
    (step : ∀ t s, allowed t → ((impl t).run s).IsQueryBoundP q (if p t then 1 else 0)) (s : σ) :
    ((simulateQ impl oa).run s).IsQueryBoundP q k := by
  induction oa using OracleComp.inductionOn generalizing k s with
  | pure x => simp [simulateQ_pure]
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded restricted
    have permitted : allowed t := by
      rcases restricted.1 with h | h
      · exact not_not.mp h
      · exact absurd h (Nat.lt_irrefl 0)
    rw [simulateQ_query_bind, StateT.run_bind]
    have rest : ∀ x ∈ support ((impl t).run s),
        ((simulateQ impl (mx x.1)).run x.2).IsQueryBoundP q (if p t then k - 1 else k) := by
      intro x _
      exact ih x.1 (bounded.2 x.1) (by simpa [permitted] using restricted.2 x.1) x.2
    have joined := isQueryBoundP_bind (step t s permitted) rest
    refine joined.mono ?_
    rcases bounded.1 with h | h
    · simp [h]
    · by_cases hp : p t
      · simp only [hp, ite_true]
        omega
      · simp [hp]

/-- A lifted probability program issues only World coin queries. -/
private theorem coin_bound {α : Type} (p : (WorldSpec n).Domain → Prop) [DecidablePred p]
    (coin : ∀ q, ¬ p (.inr (.inl (.inl q)))) (work : ProbComp α) :
    (simulateQ PqxdhRecordLiftInterface.coinLift work : OracleComp (WorldSpec n) α).IsQueryBoundP p 0 := by
  induction work using OracleComp.inductionOn with
  | pure x => simp [simulateQ_pure]
  | query_bind t mx ih =>
    rw [simulateQ_query_bind]
    change IsQueryBoundP (liftM ((WorldSpec n).query (.inr (.inl (.inl t)))) >>= _) p 0
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (coin t), fun u => ?_⟩
    simpa [coin t] using ih u

/-- The current startup retains actual constructor and Server credential draws, then pure full-pin selection. The original hash allowance remains conservative. -/
private theorem start_bound (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (identity : PqxdhJointIdentity.PublicIdentity) (p : (WorldSpec n).Domain → Prop) [DecidablePred p] (k : Nat)
    (coin : ∀ q, ¬ p (.inr (.inl (.inl q)))) (created : ∀ c, ¬ p (.inl c))
    (_hashed : ∀ bytes, p (.inr (.inl (.inr (.hash bytes)))) → 0 < k) :
    (RegistrationNativeHiddenStartup.start (n := n) setup source ensureInit identityIndex serverKeyId identity).IsQueryBoundP p k := by
  unfold RegistrationNativeHiddenStartup.start
  refine (isQueryBoundP_bind (m := k) (coin_bound p coin _) fun constructed _ => ?_).mono (by omega)
  split
  · exact isQueryBoundP_pure _ _ _
  · refine (isQueryBoundP_bind (m := k) (coin_bound p coin _) fun generated _ => ?_).mono (by omega)
    split
    · exact isQueryBoundP_pure _ _ _
    · rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (created _), fun _ => ?_⟩
      simp only [created, ite_false]
      exact isQueryBoundP_pure _ _ _

/-- Two interpreters that agree on every non-private query agree on a program that issues no private query. -/
private theorem agree_program {σ α : Type} {first second : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT σ ProbComp)}
    (agree : ∀ query, ¬ IsPrivate query → first query = second query)
    (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec α) (bounded : work.IsQueryBoundP IsPrivate 0) :
    simulateQ first work = simulateQ second work := by
  induction work using OracleComp.inductionOn with
  | pure x => simp only [simulateQ_pure]
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    have shared : ¬ IsPrivate t := bounded.1.resolve_right (Nat.lt_irrefl 0)
    simp only [simulateQ_bind, simulateQ_spec_query, agree t shared]
    congr 1
    funext u
    exact ih u (by simpa only [shared, ite_false] using bounded.2 u)

/-- On every non-private query the unfiltered nonce component is the plain source. -/
private theorem component_query (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (shared : ¬ IsPrivate query) :
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key query =
      sourceImpl true decode crypto key query := by
  rcases query with ((coin | (hash | input)) | raw) | known
  · rfl
  · rfl
  · exact (shared trivial).elim
  · exact (shared trivial).elim
  · exact (shared trivial).elim

/-- On every non-private query the unfiltered and checked nonce instrumentations coincide. -/
private theorem unfiltered_query (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (shared : ¬ IsPrivate query) :
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key query =
      RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked decode crypto key query := by
  funext before
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered,
    RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked, component_query decode crypto key query shared]

private theorem map_support {α β : Type} (mx : ProbComp α) (f g : α → β) (same : ∀ x ∈ support mx, f x = g x) :
    f <$> mx = g <$> mx := by
  simp only [map_eq_bind_pure_comp]
  exact bind_congr_of_forall_mem_support mx fun x hx => by simp only [Function.comp_apply, same x hx]

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

section Startup
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat)
    (serverKeyId : U64) (identity : PqxdhJointIdentity.PublicIdentity)

/-- The tracked startup: the effectful native startup under the guarded G3 World, from the initial World. -/
noncomputable def tracked : ProbComp (Option (RegistrationNativeHiddenStartup.Started source) × PqxdhRecordLiftWorld.State n) :=
  (simulateQ (CborRecordWorldSimulation.guarded setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route)
    (RegistrationNativeHiddenStartup.start (n := n) setup source ensureInit identityIndex serverKeyId identity)).run
    PqxdhRecordLiftWorld.initial

/-- The same startup compiled to a key-free client of the one-key CTX interface, from the counter-free initial World. -/
noncomputable def client : OracleComp AdaptiveCtxDynamicKnownKeys.Spec (Result n source) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client setup (RegistrationNativeWire.ledgerCodec wire) route
    (RegistrationNativeHiddenStartup.start (n := n) setup source ensureInit identityIndex serverKeyId identity)
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase PqxdhRecordLiftWorld.initial)

/-- Every compiled startup step is a coin, a Server installation or the pin hash, with its exact query footprint. -/
private theorem client_step (q : AdaptiveCtxDynamicKnownKeys.Spec.Domain → Prop) [DecidablePred q]
    (p : (WorldSpec n).Domain → Prop) [DecidablePred p]
    (coin : ∀ c, ¬ q (.inl (.inl (.inl c))))
    (hash : ∀ bytes, q (.inl (.inl (.inr (.inl ((), bytes))))) → p (.inr (.inl (.inr (.hash bytes)))))
    (t : (WorldSpec n).Domain)
    (s : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n × Unit)
    (allowed : startupQuery t = true) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (P := Unit) (E := Unit)) route).flattenStateT t).run s).IsQueryBoundP
      q (if p t then 1 else 0) := by
  rcases t with c | (coinQuery | request) | record
  · simp only [QueryImpl.flattenStateT, StateT.run, StateT.mk, isQueryBoundP_map_iff,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded, CborRecordWorldClient.refusal,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.initializeWorld]
    split <;> (cases s.1.server <;> exact isQueryBoundP_pure _ _ _)
  · simp [QueryImpl.flattenStateT, StateT.run, StateT.mk,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded, CborRecordWorldClient.refusal,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.privateWork,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects,
      PqxdhServerAuthCtxAmbient.coin, lift_apply, coin]
  · cases request with
    | hash bytes =>
      simp [QueryImpl.flattenStateT, StateT.run, StateT.mk,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded, CborRecordWorldClient.refusal,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.privateWork,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability,
        PqxdhServerAuthCtxAmbient.hash, lift_apply]
      intro hit
      simp [hash bytes hit]
    | _ => simp [startupQuery] at allowed
  · simp [startupQuery] at allowed

/-- Transport of a World-level query bound of the startup to the compiled client. -/
private theorem client_bound (q : AdaptiveCtxDynamicKnownKeys.Spec.Domain → Prop) [DecidablePred q]
    (p : (WorldSpec n).Domain → Prop) [DecidablePred p] (k : Nat)
    (coin : ∀ c, ¬ q (.inl (.inl (.inl c))))
    (hash : ∀ bytes, q (.inl (.inl (.inr (.inl ((), bytes))))) → p (.inr (.inl (.inr (.hash bytes)))))
    (bounded : (RegistrationNativeHiddenStartup.start (n := n) setup source ensureInit identityIndex serverKeyId identity).IsQueryBoundP p k) :
    (client (n := n) setup wire route source ensureInit identityIndex serverKeyId identity).IsQueryBoundP q k := by
  have restricting := start_bound (n := n) setup source ensureInit identityIndex serverKeyId identity
    (fun t => ¬ startupQuery t = true) 0 (by simp [startupQuery]) (by simp [startupQuery]) (by simp [startupQuery])
  have transported := restricted_bound bounded restricting
    (client_step setup wire route q p coin hash)
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase PqxdhRecordLiftWorld.initial, ())
  simpa only [client, RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client,
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client, isQueryBoundP_map_iff] using transported

/-- The startup client issues no selected seal, raw opening or known-key call: only coins and public hashes. -/
theorem private_free :
    (client (n := n) setup wire route source ensureInit identityIndex serverKeyId identity).IsQueryBoundP
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.IsPrivate 0 :=
  client_bound setup wire route source ensureInit identityIndex serverKeyId identity _ (fun _ => False) 0
    (by simp [RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.IsPrivate])
    (by simp [RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.IsPrivate])
    (start_bound setup source ensureInit identityIndex serverKeyId identity _ 0 (by simp) (by simp) (by simp))

/-- The startup client issues at most one query on the challenger's hash route: the hash of the ML-DSA public pin. -/
theorem startup_hashes :
    (client (n := n) setup wire route source ensureInit identityIndex serverKeyId identity).IsQueryBoundP
      AdaptiveCtxDynamicKnownBounds.HashRoute 1 :=
  client_bound setup wire route source ensureInit identityIndex serverKeyId identity _ (fun t => hashQuery t = true) 1
    (by simp [AdaptiveCtxDynamicKnownBounds.HashRoute, AdaptiveCtxQueryBounds.SourceHash])
    (by simp [hashQuery])
    (start_bound setup source ensureInit identityIndex serverKeyId identity _ 1 (by simp [hashQuery]) (by simp [hashQuery])
      (fun _ _ => Nat.one_pos))

/-- The startup is the prefix of the G3 hidden run of startup followed by any continuation. -/
theorem hidden_split {X : Type} (next : Option (RegistrationNativeHiddenStartup.Started source) → OracleComp (WorldSpec n) X) :
    RegistrationNativePlatformG3RecordCoupling.hidden setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route
        (RegistrationNativeHiddenStartup.start (n := n) setup source ensureInit identityIndex serverKeyId identity >>= next)
        PqxdhRecordLiftWorld.initial =
      tracked (n := n) setup wire route source ensureInit identityIndex serverKeyId identity >>= fun initialized =>
        RegistrationNativePlatformG3RecordCoupling.hidden setup
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route
          (next initialized.1) initialized.2 := by
  simp only [RegistrationNativePlatformG3RecordCoupling.hidden, tracked, simulateQ_bind, StateT.run_bind, map_bind]

/-- Under the plain source the startup client reproduces the tracked startup result, counter-free reached World and reached cache. -/
theorem client_cache (key : CtxRomAuth.CtxKey) (decode : AdaptiveCtxReceive.RawDecoder) :
    (fun result => (result.1, (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase result.2, result.2.primitive.2))) <$>
        tracked (n := n) setup wire route source ensureInit identityIndex serverKeyId identity =
      (fun result => (result.1.1, (result.1.2, result.2.cache))) <$>
        (simulateQ (sourceImpl true decode setup.source.crypto key)
          (client (n := n) setup wire route source ensureInit identityIndex serverKeyId identity)).run initialSource :=
  RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client_source setup (RegistrationNativeWire.ledgerCodec wire) key decode route
    (RegistrationNativeHiddenStartup.start (n := n) setup source ensureInit identityIndex serverKeyId identity)
    PqxdhRecordLiftWorld.initial initialSource

/-- No selected seal occurs during startup, so the unfiltered nonce component is the plain source on the startup client. -/
theorem component_client (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key)
        (client (n := n) setup wire route source ensureInit identityIndex serverKeyId identity) =
      simulateQ (sourceImpl true decode crypto key)
        (client (n := n) setup wire route source ensureInit identityIndex serverKeyId identity) :=
  agree_program (component_query decode crypto key) _ (private_free setup wire route source ensureInit identityIndex serverKeyId identity)

/-- No selected seal occurs during startup, so the unfiltered and checked nonce instrumentations agree on the startup client. -/
theorem checked_client (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
        (client (n := n) setup wire route source ensureInit identityIndex serverKeyId identity) =
      simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.checked decode crypto key)
        (client (n := n) setup wire route source ensureInit identityIndex serverKeyId identity) :=
  agree_program (unfiltered_query decode crypto key) _ (private_free setup wire route source ensureInit identityIndex serverKeyId identity)

/-- On every supported startup outcome the component state is the initial source with the reached cache, up to public hash-input instrumentation. -/
theorem startup_component (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (result : Result n source × SourceState)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key)
      (client (n := n) setup wire route source ensureInit identityIndex serverKeyId identity)).run initialSource)) :
    erase result.2 = erase { initialSource with cache := result.2.cache } := by
  rw [component_client] at supported
  obtain ⟨selected, others⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.program true decode crypto key _
    (private_free setup wire route source ensureInit identityIndex serverKeyId identity) initialSource result supported
  calc erase result.2 = ⟨(erase result.2).selected, result.2.others, result.2.cache⟩ := rfl
    _ = ⟨(erase initialSource).selected, initialSource.others, result.2.cache⟩ := by rw [selected, others]
    _ = erase { initialSource with cache := result.2.cache } := rfl

/-- Startup as a CTX client: under the unfiltered nonce component keyed by `key`, from the initial source, the startup client has exactly the law of the tracked startup. It returns the same startup result and counter-free reached World, and its component state is `initialComponent` of the reached World up to the public hash-input instrumentation. -/
theorem startup_source (decode : AdaptiveCtxReceive.RawDecoder) (key : CtxRomAuth.CtxKey) :
    (fun result => (result.1, erase result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode setup.source.crypto key)
          (client (n := n) setup wire route source ensureInit identityIndex serverKeyId identity)).run initialSource =
      (fun result => ((result.1, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase result.2),
          erase (initialComponent result.2))) <$>
        tracked (n := n) setup wire route source ensureInit identityIndex serverKeyId identity := by
  let finish : Option (RegistrationNativeHiddenStartup.Started source) ×
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n × CtxRomAuth.CtxRO.QueryCache) →
      Result n source × SourceState :=
    fun result => ((result.1, result.2.1), erase { initialSource with cache := result.2.2 })
  have mapped := congrArg (Functor.map finish) (client_cache setup wire route source ensureInit identityIndex serverKeyId identity key decode)
  simp only [Functor.map_map] at mapped
  rw [map_support _ _ (fun result => (result.1, erase { initialSource with cache := result.2.cache }))
    (fun result supported => congrArg (Prod.mk result.1)
      (startup_component setup wire route source ensureInit identityIndex serverKeyId identity decode setup.source.crypto key
        result supported)),
    component_client]
  exact mapped.symm

end Startup

section State
variable {ProviderState Platform : Type}

/-- The post-startup component of the CTX client may replace `initialComponent` in the start state of `JoinState.startup_state`: only the public hash-input instrumentation differs, and the warm backend embedding erases it. -/
theorem startup_state {source : RegistrationNativeMldsa.Source} (budget : PqxdhDeploymentInterface.Budget) (providerState : ProviderState)
    (started : RegistrationNativePublicStartup.Started source) (previous : Platform)
    (s : Nat) (key : CtxRomAuth.CtxKey) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : PqxdhRecordLiftInterface.Slot (budget.cap 4 + budget.cap 5) → CtxRomAuth.CtxNonce)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5))
    (component : SourceState) (agrees : erase component = erase (initialComponent reached)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi false
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.trackedStart (KemSK := KemSK) budget providerState started previous
          (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s key knownKeys nonces) reached) =
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.project
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore started previous,
          RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.embed
            (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s key knownKeys nonces)
            (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.closeBefore providerState reached, component)) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.startup_state]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.embed, agrees]

end State

section Network
variable {ProviderState Platform E A Reader Response : Type} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)
    (nonces : PqxdhRecordLiftInterface.Slot n → CtxRomAuth.CtxNonce) (key : CtxRomAuth.CtxKey) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (monitor : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source Platform)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)

/-- The public hash-input instrumentation of the start component is invisible to the network observation of the key-free CTX client: two start components that agree after `ComponentPublicFrame.erase` give the same observation. The two premises are the existing configuration resources of `WarmNetworkSource.network_source`. -/
theorem component_erase (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (tracker : RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Tracker n)
    (publication : RegistrationNativeExperiment.Public)
    (event : RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.PublicResult A → Bool)
    (first second : SourceState) (agrees : erase first = erase second) :
    (fun result => event (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue publication result.1.1.1)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
            RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar candidate
            provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor frontBefore closeBefore tracker)).run first =
      (fun result => event (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue publication result.1.1.1)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
            RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar candidate
            provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor frontBefore closeBefore tracker)).run second := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.network_source setup checks codec route wire source sign seed
      scalar candidate provider nonces key selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor frontBefore closeBefore converted length
      tracker first publication event,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.network_source setup checks codec route wire source sign seed
      scalar candidate provider nonces key selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor frontBefore closeBefore converted length
      tracker second publication event]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.embed, agrees]

end Network

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.Result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.Result

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.private_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.private_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.startup_hashes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.startup_hashes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.hidden_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.hidden_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.client_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.client_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.component_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.component_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.checked_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.checked_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.startup_component' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.startup_component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.startup_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.startup_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.startup_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.startup_state

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.component_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.component_erase
