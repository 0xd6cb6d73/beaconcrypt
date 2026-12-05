-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource
import BeaconcryptCore.Computational.PqxdhServerAuthCtxAmbient
/-! Per-slot key-free CTX client of the initial-payload left-or-right bound.

For each experiment bit, each accept-ordinal/Beacon-owner target `t` and each initial-key slot `s` (one of the `B + F` Build/Finish demand slots), `slotCore` is one adaptive client of the one-key CTX interface `AdaptiveCtxDynamicKnownKeys.Spec`. It holds no CTX key and no hash cache. Through forwarded coins (`PqxdhServerAuthCtxAmbient.coin`) it draws the challenger prefix exactly as the hidden game normal form does (`LorHiddenForm.draw`: identity seed, static DH scalar, KEM profile with the challenge key at owner `t.2`, uniform KEM shared-secret candidate) and its own uniform key table and nonce table. It then runs the key-free startup client of `LorStartupClient` (the effectful native startup on the counter-free World) and, after a successful startup, the complete initial-payload CTX client `InitialPayloadCtxClient.compile` with selected owner `t.2`, selected accept ordinal `t.1`, selected slot `s`, its own known-key and nonce tables, the startup frontend, the initial masked backend and the reached World (`attack`). Its outcome is the named network value of `WarmNetworkSource` together with the private slot tracker, or `none` after a failed startup. `decision` observes the target event of `InitialPayloadLorPick` together with tracker slot `s`, and `unfiltered` is the per-slot game in which the challenger samples the selected key and runs the slot event under the unfiltered nonce component `InitialPayloadNonceSource.unfiltered` from `AdaptiveCtxDynamicKnownKeys.initialSource` (`unfiltered_decision`).

`slot_source` is the per-slot source law: the unfiltered per-slot game for any public event equals in distribution the tracked warm run `warm` (the tracked startup `LorStartupClient.tracked`, then the same attacker-phase client under the source component `InitialPayloadNonceSource.component` from the initial source carrying the reached hash cache) whose prefix is drawn as in the hidden game normal form and whose material table is `join (update keys s key) nonces` for uniform key and nonce tables and an independent uniform challenger key, observed through the event together with tracker slot `s`. `slot_uniform` states the same over one uniform material table (`InitialPayloadCtxProviderTables.selected_key`). The proof erases the private nonce flag (`NonceSource.unfiltered_program`), shows that forwarded coins leave the component unchanged, replaces the startup client run by the tracked startup (`LorStartupClient.startup_component`, `client_cache`, `component_client`) because the attacker phase reads its start component only up to the public hash-input instrumentation (`WarmCtxSource.client_source`, whose warm embedding erases it and keeps the tracker), drops the selected cell of the client's known-key table (`InitialPayloadCtxClient.selected_cell_erased`) and moves the challenger key draw behind the independent prefix draw. `table_glue` and `table_self` identify these tables with the warm material journal table `WarmMaterialJournal.table`.

`warm_stage` and `after_warm` connect the tracked warm run to the hidden game: for every slot `s` and every material table, the public event of `warm` is the tracked startup followed by the hidden-form stage `LorHiddenForm.stage` (`LorJoin.stage_ctx`), and the hidden game after its draws, `LorHiddenForm.after` with its public startup, has the same law (`LorHiddenForm.after_native`, `LorStartupClient.hidden_split`, `G3UniformOpaqueNative.hidden_source`). These two take the existing configuration resources `Conversion view` and `AeadLength` of `WarmNetworkSource.network_source`; all other statements have no premise. Every statement is an exact equality or an equality in distribution: there is no loss term, no cryptographic premise and no caller-supplied execution equality. The joint law of the public event and the tracker under different selected slots `s` at one fixed table is not compared here. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables (KeyTable NonceTable join)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix draw)
open AdaptiveCtxDynamicKnownKeys (SourceState initialSource)

/-- The per-slot client outcome: on a successful startup, the public result and the private slot tracker; `none` on a failed startup. -/
abbrev Outcome (A : Type) (budget : Budget) := Option (PublicResult A × Tracker (budget.cap 4 + budget.cap 5))

/-- The known-key table of a key table, indexed by slot number; numbers outside the slot range read the default key. -/
def knownOf {n : Nat} (keys : KeyTable n) : Nat → CtxRomAuth.CtxKey :=
  fun i => if h : i < n then keys ⟨i, h⟩ else default

/-- The slot event: the public event holds and the tracker recorded slot `s`. -/
def slotEvent {A : Type} {budget : Budget} (event : PublicResult A → Bool) (s : Slot budget) (outcome : Outcome A budget) : Bool :=
  outcome.any fun value => event value.1 && decide (value.2.selected = some s)

private theorem state_map_apply {X Y σ : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT σ m X) (state : σ) :
    (f <$> work) state = (fun result => (f result.1, result.2)) <$> work state := by
  change (f <$> work).run state = _
  rw [StateT.run_map]
  rfl

private theorem state_lift_apply {X σ : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    (work : m X) (state : σ) :
    (monadLift work : StateT σ m X) state = (fun value => (value, state)) <$> work := by
  change (work >>= fun value => pure (value, state)) = _
  rw [bind_pure_comp]

/-- A forwarded coin leaves the complete component state unchanged and returns the uniform draw. -/
private theorem coin_query (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (query : unifSpec.Domain) (before : SourceState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key)
      (PqxdhServerAuthCtxAmbient.coin query)).run before =
      (fun value => (value, before)) <$> (unifSpec.query query : ProbComp _) := by
  simp [PqxdhServerAuthCtxAmbient.coin, RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component,
    AdaptiveCtxDynamicKnownKeys.sourceImpl, AdaptiveCtxSharedModes.localImpl, AdaptiveCtxSharedHash.localImpl,
    AdaptiveCtxSharedHash.hashImpl, StateT.run, state_map_apply, state_lift_apply]

/-- A complete forwarded sampler leaves the component state unchanged and has the law of the sampler. -/
private theorem coins_run {X : Type} (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (work : ProbComp X) (before : SourceState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component decode crypto key)
      (simulateQ PqxdhServerAuthCtxAmbient.coin work)).run before = (fun value => (value, before)) <$> work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp
  | query_bind query continuation ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, coin_query, bind_map_left, map_bind, ih]

/-- The known-key table of an updated key table is the updated known-key table. -/
private theorem knownOf_update {n : Nat} (keys : KeyTable n) (s : PqxdhRecordLiftInterface.Slot n) (key : CtxRomAuth.CtxKey) :
    knownOf (Function.update keys s key) = Function.update (knownOf keys) s.val key := by
  funext i
  by_cases same : i = s.val
  · subst same
    simp only [knownOf, s.isLt, _root_.dite_true, Function.update_self]
  · rw [Function.update_of_ne same]
    by_cases bounded : i < n
    · have other : (⟨i, bounded⟩ : PqxdhRecordLiftInterface.Slot n) ≠ s := fun h => same (congrArg Fin.val h)
      simp only [knownOf, bounded, _root_.dite_true, Function.update_of_ne other]
    · simp only [knownOf, bounded, _root_.dite_false]

/-- Table glue: the material table with the selected key written into slot `s` is the warm material journal table with selected slot `s`, challenge key `key` and the client's known-key table. -/
theorem table_glue {n : Nat} (keys : KeyTable n) (nonces : NonceTable n) (s : PqxdhRecordLiftInterface.Slot n)
    (key : CtxRomAuth.CtxKey) :
    join (Function.update keys s key) nonces =
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s.val key (knownOf keys) nonces := by
  funext slot
  by_cases same : slot = s
  · subst same
    simp only [join, RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table, Function.update_self, ite_true]
  · have distinct : slot.val ≠ s.val := fun h => same (Fin.ext h)
    simp only [join, RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table, Function.update_of_ne same,
      distinct, ite_false, knownOf, slot.isLt, _root_.dite_true]

/-- Every material table is the warm material journal table of its own selected cell, known keys and nonces, for every slot `s`. -/
theorem table_self {n : Nat} (materials : RegistrationNativeG3Tables.MaterialTable n) (s : PqxdhRecordLiftInterface.Slot n) :
    materials = RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s.val (materials s).1
      (knownOf fun slot => (materials slot).1) (fun slot => (materials slot).2) := by
  funext slot
  by_cases same : slot = s
  · subst same
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table, ite_true]
  · have distinct : slot.val ≠ s.val := fun h => same (Fin.ext h)
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table, distinct, ite_false, knownOf,
      slot.isLt, _root_.dite_true]

section Client
variable {I KemSK Platform E A : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (placeholder : ratchet.RatchetMaterial) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (previous : Platform) (budget : Budget) (t : Target budget) (s : Slot budget)

/-- The attacker phase as a key-free CTX client: after a successful startup, the complete initial-payload CTX client with selected owner `t.2`, selected accept ordinal `t.1`, selected slot `s`, the client's own known-key and nonce tables, the startup frontend and the reached counter-free World, observed through the network value and the slot tracker. -/
noncomputable def attack (p : Prefix KemSK) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : NonceTable (budget.cap 4 + budget.cap 5)) (started : RegistrationNativePublicStartup.Started source)
    (world : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State (budget.cap 4 + budget.cap 5)) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec (Outcome A budget) :=
  (fun result => some (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue
      ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩ result.1.1, result.2.2)) <$>
    RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks (RegistrationNativeWire.ledgerCodec wire)
      route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source
      (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
      (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
        p.profile.challenge p.candidate)
      nonces t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      s.val knownKeys placeholder serverKeyId bounds bit
      (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) {}
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore started previous)
      (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial (KemSK := KemSK)
        (none : RegistrationNativeKemSwitchSource.Phase), world) {}

/-- The client after its draws: the key-free startup client, then on success the attacker phase with selected slot `s`. -/
noncomputable def afterDraws (p : Prefix KemSK) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : NonceTable (budget.cap 4 + budget.cap 5)) : OracleComp AdaptiveCtxDynamicKnownKeys.Spec (Outcome A budget) := do
  let initialized ← RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.client (n := budget.cap 4 + budget.cap 5)
    setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys p.seed)
  match initialized.1 with
  | none => pure none
  | some started =>
    attack setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p knownKeys nonces started.native
      initialized.2

/-- The per-slot key-free CTX client: the challenger prefix and the client's own key and nonce tables are drawn through forwarded coins, the startup runs as the key-free startup client, and on success the attacker phase runs with selected slot `s`. -/
noncomputable def slotCore : OracleComp AdaptiveCtxDynamicKnownKeys.Spec (Outcome A budget) := do
  let p ← simulateQ PqxdhServerAuthCtxAmbient.coin (draw setup budget t)
  let keys ← simulateQ PqxdhServerAuthCtxAmbient.coin ($ᵗ KeyTable (budget.cap 4 + budget.cap 5))
  let nonces ← simulateQ PqxdhServerAuthCtxAmbient.coin ($ᵗ NonceTable (budget.cap 4 + budget.cap 5))
  afterDraws setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration
    reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p (knownOf keys) nonces

/-- The per-slot decision client at event side `w`: the target event of `InitialPayloadLorPick` and tracker slot `s`. -/
noncomputable def decision (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec Bool :=
  slotEvent (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit) s <$>
    slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration
      reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s

/-- The unfiltered-nonce per-slot game for a public event `event`: the challenger samples the selected CTX key and runs the slot event client under the unfiltered nonce component from the initial source. -/
noncomputable def unfiltered (event : PublicResult A → Bool) : ProbComp Bool := do
  let key ← $ᵗ CtxRomAuth.CtxKey
  Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
    (slotEvent event s <$> slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s)).run
    (initialSource, false)

/-- The tracked warm run over a material table: the tracked startup, then on success the same attacker-phase CTX client with the challenger key, known keys and nonces read from the table, under the source component from the initial source carrying the reached hash cache. -/
noncomputable def warm (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) : ProbComp (Outcome A budget) := do
  let initialized ← RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked (n := budget.cap 4 + budget.cap 5)
    setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys p.seed)
  match initialized.1 with
  | none => pure none
  | some started =>
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto (materials s).1)
      (attack setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer
        reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p
        (knownOf fun slot => (materials slot).1) (fun slot => (materials slot).2) started.native
        (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase initialized.2))).run
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.initialComponent initialized.2)

/-- The attacker phase ignores the selected cell of its known-key table. -/
private theorem attack_cell (p : Prefix KemSK) (knownKeys : Nat → CtxRomAuth.CtxKey) (replacement : CtxRomAuth.CtxKey)
    (nonces : NonceTable (budget.cap 4 + budget.cap 5)) (started : RegistrationNativePublicStartup.Started source)
    (world : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State (budget.cap 4 + budget.cap 5)) :
    attack setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased
        helper writer placeholder bounds bit adversary previous budget t s p (Function.update knownKeys s.val replacement) nonces
        started world =
      attack setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased
        helper writer placeholder bounds bit adversary previous budget t s p knownKeys nonces started world := by
  unfold attack
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.selected_cell_erased]

/-- The observed attacker phase under the source component is the warm tracked source program of its table, observed through the network value and the tracker. -/
private theorem attack_source (p : Prefix KemSK) (key : CtxRomAuth.CtxKey) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : NonceTable (budget.cap 4 + budget.cap 5)) (started : RegistrationNativePublicStartup.Started source)
    (world : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State (budget.cap 4 + budget.cap 5))
    (component : SourceState) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (attack setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased
        helper writer placeholder bounds bit adversary previous budget t s p knownKeys nonces started world)).run component =
      (fun result => some (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNetworkSource.networkValue
          ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩ result.1.1, result.2.2)) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.sourceProgram setup checks
          (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source
          (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
            p.profile.challenge p.candidate)
          (RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table s.val key knownKeys nonces) key
          t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
          s.val knownKeys placeholder serverKeyId bounds bit
          (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩) {}
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.frontBefore started previous)
          (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial (KemSK := KemSK)
            (none : RegistrationNativeKemSwitchSource.Phase), world) {} component := by
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.client_source]
  unfold attack
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

/-- The observed attacker phase depends on its start component only up to the public hash-input instrumentation. -/
private theorem attack_erase (p : Prefix KemSK) (key : CtxRomAuth.CtxKey) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (nonces : NonceTable (budget.cap 4 + budget.cap 5)) (started : RegistrationNativePublicStartup.Started source)
    (world : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State (budget.cap 4 + budget.cap 5))
    (first second : SourceState)
    (agrees : RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase first =
      RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase second) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (attack setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased
        helper writer placeholder bounds bit adversary previous budget t s p knownKeys nonces started world)).run first =
      Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (attack setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased
        helper writer placeholder bounds bit adversary previous budget t s p knownKeys nonces started world)).run second := by
  rw [attack_source, attack_source]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadWarmCtxSource.sourceProgram
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.embed,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.embed, agrees]

omit primitive in
/-- Replacing the key-free startup client run by the tracked startup, for every continuation that reads the post-startup component only up to the public hash-input instrumentation. -/
private theorem startup_bind {n : Nat} {β : Type} (key : CtxRomAuth.CtxKey) (identity : PqxdhJointIdentity.PublicIdentity)
    (next : RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.Result n source × SourceState → ProbComp β)
    (invariant : ∀ outcome first second, RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase first =
      RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase second → next (outcome, first) = next (outcome, second)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.client (n := n) setup wire route source ensureInit
        identityIndex serverKeyId identity)).run initialSource >>= next =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked (n := n) setup wire route source ensureInit
          identityIndex serverKeyId identity >>= fun initialized =>
        next ((initialized.1, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase initialized.2),
          RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.initialComponent initialized.2) := by
  have supported := bind_congr_of_forall_mem_support
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.client (n := n) setup wire route source ensureInit
        identityIndex serverKeyId identity)).run initialSource)
    (f := next) (g := fun result => next (result.1, { initialSource with cache := result.2.cache }))
    (fun result reached => invariant result.1 _ _
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.startup_component setup wire route source ensureInit
        identityIndex serverKeyId identity RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key
        result reached))
  rw [supported]
  have cache := RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.client_cache (n := n) setup wire route source
    ensureInit identityIndex serverKeyId identity key RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.component_client] at cache
  have mapped := congrArg (fun work => work >>= fun result =>
    next ((result.1, result.2.1), { initialSource with cache := result.2.2 })) cache
  simp only [bind_map_left] at mapped
  exact mapped.symm

/-- After the client's draws, the slot event under the source component with challenger key `key` is the slot event of the tracked warm run over the table with `key` written into slot `s`. -/
private theorem draws_source (event : PublicResult A → Bool) (key : CtxRomAuth.CtxKey) (p : Prefix KemSK)
    (keys : KeyTable (budget.cap 4 + budget.cap 5)) (nonces : NonceTable (budget.cap 4 + budget.cap 5)) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (slotEvent event s <$> afterDraws setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p
        (knownOf keys) nonces)).run initialSource =
      slotEvent event s <$> warm setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p
        (join (Function.update keys s key) nonces) := by
  have glueKey : (join (Function.update keys s key) nonces s).1 = key := by
    simp only [join, Function.update_self]
  have glueKnown : (knownOf fun slot => (join (Function.update keys s key) nonces slot).1) =
      Function.update (knownOf keys) s.val key := knownOf_update keys s key
  have glueNonce : (fun slot => (join (Function.update keys s key) nonces slot).2) = nonces := rfl
  unfold afterDraws warm
  rw [simulateQ_map, StateT.run_map, Functor.map_map, simulateQ_bind, StateT.run_bind, map_bind]
  refine (startup_bind setup wire route source ensureInit identityIndex serverKeyId key (setup.joint.publicKeys p.seed) _ ?_).trans ?_
  · rintro ⟨_ | started, world⟩ first second agrees
    · simp
    · have same := congrArg (Functor.map (slotEvent event s)) (attack_erase setup checks wire route source serverKeyId view failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget
        t s p key (knownOf keys) nonces started.native world first second agrees)
      simp only [Functor.map_map] at same ⊢
      exact same
  · rw [map_bind]
    apply bind_congr
    rintro ⟨_ | started, reached⟩
    · simp
    · simp only [glueKey, glueKnown, glueNonce, attack_cell, Functor.map_map]

/-- The unfiltered per-slot game, with the private nonce flag erased and the client's draws made explicit: the challenger key, then the challenger prefix and the client's key and nonce tables, then the tracked warm run over the table with the challenger key in slot `s`. -/
private theorem unfiltered_explicit (event : PublicResult A → Bool) :
    unfiltered setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s event = (do
      let key ← $ᵗ CtxRomAuth.CtxKey
      let p ← draw setup budget t
      let keys ← $ᵗ KeyTable (budget.cap 4 + budget.cap 5)
      let nonces ← $ᵗ NonceTable (budget.cap 4 + budget.cap 5)
      slotEvent event s <$> warm setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p (join (Function.update keys s key) nonces)) := by
  unfold unfiltered
  apply bind_congr
  intro key
  have flagged := congrArg (Functor.map Prod.fst)
    (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered_program
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key
      (slotEvent event s <$> slotCore setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s) (initialSource, false))
  simp only [Functor.map_map] at flagged
  refine flagged.trans ?_
  unfold slotCore
  simp only [map_bind, simulateQ_bind, StateT.run_bind, coins_run, bind_map_left, draws_source]

/-- Per-slot source law: the unfiltered per-slot game for any public event equals in distribution the tracked warm run whose challenger prefix is drawn as in the hidden game normal form and whose material table is the uniform key and nonce tables with an independent uniform challenger key written into slot `s`, observed through the event together with tracker slot `s`. -/
theorem slot_source (event : PublicResult A → Bool) :
    unfiltered setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s event =ᵈ (do
      let p ← draw setup budget t
      let key ← $ᵗ CtxRomAuth.CtxKey
      let keys ← $ᵗ KeyTable (budget.cap 4 + budget.cap 5)
      let nonces ← $ᵗ NonceTable (budget.cap 4 + budget.cap 5)
      slotEvent event s <$> warm setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p (join (Function.update keys s key) nonces)) := by
  rw [unfiltered_explicit]
  exact OracleComp.EvalDistEq.bind_bind_swap ($ᵗ CtxRomAuth.CtxKey) (draw setup budget t) _

/-- Per-slot source law over the uniform material table of the hidden game normal form. -/
theorem slot_uniform (event : PublicResult A → Bool) :
    unfiltered setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s event =ᵈ (do
      let p ← draw setup budget t
      let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
      slotEvent event s <$> warm setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p materials) := by
  refine (slot_source setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s event).trans ?_
  apply _root_.EvalDistEq.bind_right
  intro p
  have law := RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables.selected_key s
    (fun materials => slotEvent event s <$> warm setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p materials) Bool pure
  simp only [bind_pure] at law
  exact (_root_.EvalDistEq.of_evalDist_eq law).symm

/-- The public event of the tracked warm run is the tracked startup followed by the hidden-form stage `LorHiddenForm.stage` over the same table, for every selected slot `s`. The two premises are the existing configuration resources of `WarmNetworkSource.network_source`. -/
theorem warm_stage (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (event : PublicResult A → Bool) (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
    (fun outcome => outcome.any fun value => event value.1) <$> warm setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p materials =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked (n := budget.cap 4 + budget.cap 5)
          setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys p.seed) >>= fun initialized =>
        RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage setup checks wire route source serverKeyId view
          failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary event budget t p
          materials previous (initialized.1.map RegistrationNativeHiddenStartup.Started.native, initialized.2) := by
  unfold warm
  rw [map_bind]
  apply bind_congr
  rintro ⟨_ | started, reached⟩
  · simp [RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage]
  · have joined := RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.stage_ctx (setup := setup) (checks := checks)
      (wire := wire) (route := route) (source := source) (serverKeyId := serverKeyId) (view := view) (failure := failure)
      (allocation := allocation) (reserveRegistration := reserveRegistration) (reservePeer := reservePeer)
      (reserveFrame := reserveFrame) (erased := erased) (helper := helper) (writer := writer) (bounds := bounds) (bit := bit)
      (adversary := adversary) (event := event) (key := (materials s).1) budget t p s.val (knownOf fun slot => (materials slot).1)
      (fun slot => (materials slot).2) previous started.native reached converted length placeholder {}
    rw [← table_self materials s] at joined
    simp only [Option.map_some]
    rw [joined]
    unfold attack
    simp only [simulateQ_map, StateT.run_map, Functor.map_map, Option.any_some]
    rfl

/-- The hidden-form stage after the hidden game's public startup equals, in law, the same stage after the tracked startup of the per-slot client. -/
private theorem after_tracked (event : PublicResult A → Bool) (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary
        event budget t p materials previous =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked (n := budget.cap 4 + budget.cap 5)
          setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys p.seed) >>= fun initialized =>
        RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage setup checks wire route source serverKeyId view
          failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary event budget t p
          materials previous (initialized.1.map RegistrationNativeHiddenStartup.Started.native, initialized.2) := by
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after_native]
  unfold RegistrationNativePlatformG3UniformOpaqueNative.actual RegistrationNativePlatformG3UniformOpaqueNative.publicProgram
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.hidden_split, map_bind, map_bind]
  apply bind_congr
  rintro ⟨_ | started, reached⟩
  · simp [RegistrationNativePlatformG3UniformOpaqueNative.body, RegistrationNativePlatformG3RecordCoupling.hidden,
      RegistrationNativePlatformG3UniformOpaqueNative.observation,
      RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage]
  · rw [Option.map_some, ← RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage_opaque,
      RegistrationNativePlatformG3UniformOpaqueNative.hidden_source]
    simp only [RegistrationNativePlatformG3RecordCoupling.hidden, RegistrationNativePlatformG3UniformOpaqueNative.body,
      simulateQ_map, StateT.run_map, Functor.map_map, RegistrationNativePlatformG3UniformOpaqueNative.observation]

/-- The hidden game after its draws, `LorHiddenForm.after` over any material table, is the public event of the tracked warm run of the per-slot client over the same table, for every selected slot `s`. The two premises are the existing configuration resources of `WarmNetworkSource.network_source`. -/
theorem after_warm (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (event : PublicResult A → Bool) (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after setup checks wire route source ensureInit identityIndex
        serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds bit adversary
        event budget t p materials previous =
      (fun outcome => outcome.any fun value => event value.1) <$> warm setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s p materials := by
  rw [after_tracked, warm_stage setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s converted length]

/-- The unfiltered per-slot game at a target event is the unfiltered nonce run of the per-slot decision client. -/
theorem unfiltered_decision (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) :
    unfiltered setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit) = (do
      let key ← $ᵗ CtxRomAuth.CtxKey
      Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
          RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        (decision setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s guess w)).run (initialSource, false)) := rfl

end Client

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.Outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.Outcome

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.knownOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.knownOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slotEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slotEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.table_glue' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.table_glue

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.table_self' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.table_self

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.attack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.attack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.afterDraws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.afterDraws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slotCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slotCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.unfiltered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.unfiltered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.warm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.warm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.unfiltered_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.unfiltered_decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slot_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slot_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slot_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.slot_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.warm_stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.warm_stage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.after_warm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.after_warm
