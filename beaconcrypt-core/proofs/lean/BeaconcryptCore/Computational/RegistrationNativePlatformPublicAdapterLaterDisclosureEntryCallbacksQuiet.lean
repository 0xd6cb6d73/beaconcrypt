-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent
/-! Root-free low callbacks of the later-disclosure entry layer and their exact source equation.

Every low callback except Accept, Build and Finish (coin, Beacon create, Init bundle, public HMAC, public hash, Server and Beacon record sends including the trusted oversized-send refusals) touches only five coordinates of the entry state: the native Server World, the Beacon owners, the parsed-Accept counter, the external platform and the private KEM provider. `Core` collects exactly these coordinates, `entryZoom` and `wordZoom` run a program on them inside the entry state and inside the Codex Word state, and `restore_frame` shows that such a program commutes with the mathematical root restoration for every root map and every Word root history, because the restored Server keeps the root-reference control, pin, replay set and session tokens untouched.

`coreQuiet` is the root-free body of each quiet callback on `Core`: the actual World effect interpreter with the Current uniform mask for coins and hashes; the actual public HMAC; the actual ordinary guarded record World for record sends, read through the stored Beacon owner table; and, for Beacon create and Init bundle, the actual monad-generic frontend programs (`RegistrationNativeBeaconFrontend.create`, `RegistrationNativePlatformGenericBundle.program`) run on the owners and the erased World with the actual World effects, the actual Server-role primitive service, the actual early KEM provider and the platform writer, followed by the same World re-join and uniform masks as the actual `RegistrationNativeKemBeaconCompiler.beacon` wrapper. The raw low parsing (`RegistrationNativeRawAdapter.adapter`, pin parsing and `resultOption`) is retained exactly.

`codex_quiet` shows, for every Codex Word state, that the actual Codex low callback of the ordinal-indexed archival service (`ArchivalIndexedExpand.service` with the concrete Current ambient) is the root-coin lift of `wordZoom (coreQuiet ...)`. `quiet_source` composes it with `restore_frame`: the entry callback `quietLocal`, restored with any roots and history, is exactly the Codex callback on the restored state, with no premise. `quiet_real` and `quiet_uniform` give the oracle-level forms under the real entry service and the uniform-root service, `quiet_frame` and `quiet_wellFormed` show that the root-reference frontend, the entry table and the in-flight keys are unchanged and the entry invariant is preserved, and `quiet_value_free` shows that no quiet callback issues an entry value request. No root map, root rendering or root-carrying memo occurs in the executable callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State restore)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)

/-- The five state coordinates that every quiet callback reads or writes: native Server World, Beacon owners, parsed-Accept counter, platform and private KEM provider. -/
structure Core (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) where
  world : RegistrationServerRootCompiler.Local n
  beacons : RegistrationNativeBeaconFrontend.State mlSource
  parsedAccepts : Nat
  platform : P
  provider : RegistrationNativeSecretWordKemProvider.State KemSK

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

abbrev WordState (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) :=
  RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (KemSK := KemSK) (P := P)

def wordCore (w : WordState n mlSource KemSK P) : Core n mlSource KemSK P :=
  ⟨w.1.1.server.world, w.1.1.beacons, w.1.1.parsedAccepts, w.1.2, w.2.1⟩

def wordPut (w : WordState n mlSource KemSK P) (c : Core n mlSource KemSK P) : WordState n mlSource KemSK P :=
  (({ w.1.1 with server := { w.1.1.server with world := c.world }, beacons := c.beacons, parsedAccepts := c.parsedAccepts },
    c.platform), (c.provider, w.2.2))

def entryCore (e : State n mlSource KemSK P) : Core n mlSource KemSK P :=
  ⟨e.world, e.beacons, e.parsedAccepts, e.platform, e.provider⟩

def entryPut (e : State n mlSource KemSK P) (c : Core n mlSource KemSK P) : State n mlSource KemSK P :=
  ⟨e.front, c.world, c.beacons, c.parsedAccepts, c.platform, c.provider, e.entries, e.inFlight⟩

/-- Runs a `Core` program inside the Codex Word state; the Server control, pin, replay set, session tokens and the Word root history are untouched. -/
def wordZoom {α : Type} (work : StateT (Core n mlSource KemSK P) ProbComp α) :
    StateT (WordState n mlSource KemSK P) ProbComp α := fun w =>
  (fun result => (result.1, wordPut w result.2)) <$> work.run (wordCore w)

/-- Runs a `Core` program inside the entry state; the root-reference frontend, entry table and in-flight keys are untouched. -/
def entryZoom {α : Type} (work : StateT (Core n mlSource KemSK P) ProbComp α) :
    StateT (State n mlSource KemSK P) ProbComp α := fun e =>
  (fun result => (result.1, entryPut e result.2)) <$> work.run (entryCore e)

theorem core_restore (roots : Roots) (history) (e : State n mlSource KemSK P) :
    wordCore (restore roots history e) = entryCore e := rfl

theorem put_restore (roots : Roots) (history) (e : State n mlSource KemSK P) (c : Core n mlSource KemSK P) :
    wordPut (restore roots history e) c = restore roots history (entryPut e c) := rfl

/-- A program on the quiet coordinates commutes with root restoration for every root map and every Word root history. -/
theorem restore_frame {α : Type} (work : StateT (Core n mlSource KemSK P) ProbComp α) (roots : Roots) (history)
    (e : State n mlSource KemSK P) :
    Prod.map id (restore roots history) <$> (entryZoom work).run e = (wordZoom work).run (restore roots history e) := by
  simp only [entryZoom, wordZoom, StateT.run, Functor.map_map, Prod.map, id_eq]
  rfl

theorem wordCore_put (w : WordState n mlSource KemSK P) (c : Core n mlSource KemSK P) : wordCore (wordPut w c) = c := rfl
theorem wordPut_put (w : WordState n mlSource KemSK P) (c d : Core n mlSource KemSK P) :
    wordPut (wordPut w c) d = wordPut w d := rfl
theorem wordPut_core (w : WordState n mlSource KemSK P) : wordPut w (wordCore w) = w := rfl

open PqxdhCorrelatedExpand (RootSpec rootCoins)
open PqxdhKemIndCca

variable {E : Type} {ι : Type} {base : OracleSpec ι}

private abbrev WordSpec := RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.Spec (n := n) (source := mlSource) (E := E) (KemSK := KemSK)
private abbrev ActualSpec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := mlSource) (E := E) (KemSK := KemSK)

private def zeroSecret : MlKemSharedSecret := List.Vector.replicate 32 0
private def zeroCiphertext : MlKem768Ciphertext := List.Vector.replicate 1088 0

private noncomputable def realizeWord : QueryImpl (ActualSpec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK))
    (OracleComp (WordSpec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)))
  | .inl (.inl query) => (WordSpec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)).query (.inl query)
  | .inl (.inr (.inl .create)) => (WordSpec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)).query (.inr (.inl (.inl (.inr (.inl .create)))))
  | .inl (.inr (.inl (.reveal handle))) => (WordSpec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)).query (.inr (.inl (.inl (.inr (.inl (.reveal handle))))))
  | .inl (.inr (.inl (.decapsulate _ _))) => pure none
  | .inl (.inr (.inr _)) => pure (zeroCiphertext, zeroSecret)
  | .inr (.inl _) => pure .None
  | .inr (.inr query) => (WordSpec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)).query (.inr (.inr query))

private theorem compile_eq {α : Type} (work : OracleComp (ActualSpec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)) α)
    (allowed : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (KemSK := KemSK))) :
    RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile work allowed = simulateQ realizeWord work := by
  have same : RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery (n := n) (source := mlSource) (E := E) (KemSK := KemSK) =
      realizeWord ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordLiteral.sourceQuery := by
    funext ⟨query, literal⟩
    simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalWordLiteral.sourceQuery, simulateQ_spec_query]
    rcases query with ((ambientQuery | ((create | decapsulate | reveal) | key)) | (request | hmacQuery))
    all_goals first | exact False.elim literal | rfl
  unfold RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile
  rw [same, QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict_source]

private theorem lift_run {κ S α : Type} {spec : OracleSpec κ} (outer : QueryImpl spec (StateT S (OracleComp RootSpec)))
    (inner : QueryImpl spec (StateT S ProbComp)) (step : ∀ query before, (outer query).run before = rootCoins ((inner query).run before))
    (work : OracleComp spec α) (before : S) :
    (simulateQ outer work).run before = rootCoins ((simulateQ inner work).run before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, step, rootCoins, OracleComp.liftComp_bind]
    exact bind_congr fun result => ih result.1 result.2


open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)

section Codex
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ambient : QueryImpl (Ambient (n := n) (source := mlSource) (E := E)) (StateT (Native (n := n) (source := mlSource) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

private noncomputable def plain : QueryImpl (WordSpec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK))
    (StateT (WordState n mlSource KemSK P) ProbComp)
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed (.inl query)
  | .inr (.inl (.inl query)) => RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed (.inr query)
  | .inr (.inl (.inr _)) => pure .None
  | .inr (.inr query) => pure (setup.hmac.eval query.1 query.2)

private theorem family_realize (query : (ActualSpec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState n mlSource KemSK P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed)
      (realizeWord query)).run before =
      rootCoins ((simulateQ (plain setup ambient selected pairs publicKey challenge exposed) (realizeWord query)).run before) := by
  rcases query with ((ambientQuery | ((create | decapsulate | reveal) | key)) | (request | hmacQuery))
  all_goals simp only [realizeWord, simulateQ_spec_query, simulateQ_pure]
  all_goals first
    | exact id_map _
    | rfl

private theorem family_literal {α : Type} (work : OracleComp (ActualSpec (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK)) α)
    (allowed : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (KemSK := KemSK)))
    (before : WordState n mlSource KemSK P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile work allowed)).run before =
      rootCoins ((simulateQ (plain setup ambient selected pairs publicKey challenge exposed ∘ₛ realizeWord) work).run before) := by
  rw [compile_eq, ← QueryImpl.simulateQ_compose]
  exact lift_run _ _ (family_realize setup ambient selected pairs publicKey challenge exposed) work before

private noncomputable def kem : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Spec n mlSource E KemSK)
    (StateT (WordState n mlSource KemSK P) ProbComp) :=
  (plain setup ambient selected pairs publicKey challenge exposed ∘ₛ realizeWord) ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed

private theorem kem_ambient (query : (Ambient (n := n) (source := mlSource) (E := E)).Domain) (before : WordState n mlSource KemSK P) :
    (kem setup ambient selected pairs publicKey challenge exposed (.inl query)).run before =
      (fun result => (result.1, (result.2, before.2))) <$> (ambient query).run before.1 := by
  simp only [kem, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, realizeWord]
  rfl

private theorem kem_create (before : WordState n mlSource KemSK P) :
    (kem setup ambient selected pairs publicKey challenge exposed (.inr (.inl .create))).run before =
      (fun result => (result.1, (before.1, (result.2, before.2.2)))) <$>
        (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge (.inr (.inl .create))).run before.2.1 := by
  simp only [kem, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, realizeWord]
  rfl

private theorem kem_reveal (handle : Nat) (before : WordState n mlSource KemSK P) :
    (kem setup ambient selected pairs publicKey challenge exposed (.inr (.inl (.reveal handle)))).run before =
      (fun result => (result.1, (before.1, (result.2, before.2.2)))) <$>
        (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge (.inr (.inl (.reveal handle)))).run before.2.1 := by
  simp only [kem, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, realizeWord]
  rfl

end Codex

def maskLocal (world : RegistrationServerRootCompiler.Local n) : RegistrationServerRootCompiler.Local n :=
  { world with world := (RegistrationNativeKemWorldUniform.mask world.world.1, world.world.2) }

def maskCore (c : Core n mlSource KemSK P) : Core n mlSource KemSK P := { c with world := maskLocal c.world }

/-- The actual World effect leaf with the Current uniform mask (`RegistrationNativeKemServerInterface.other` at `.world`). -/
noncomputable def worldCore (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) :
    StateT (Core n mlSource KemSK P) ProbComp ((PqxdhRecordLiftInterface.EnvEffects n).Range query) := fun c =>
  (fun result => (result.1, { c with world := maskLocal { c.world with world := (result.2, c.world.world.2) } })) <$>
    (PqxdhRecordLiftWorld.effects query).run c.world.world.1

theorem wordZoom_bind {α β : Type} (first : StateT (Core n mlSource KemSK P) ProbComp α)
    (next : α → StateT (Core n mlSource KemSK P) ProbComp β) (before : WordState n mlSource KemSK P) :
    (wordZoom (first >>= next)).run before =
      (wordZoom first).run before >>= fun result => (wordZoom (next result.1)).run result.2 := by
  change (fun result => (result.1, wordPut before result.2)) <$> (first >>= next).run (wordCore before) = _
  rw [StateT.run_bind, map_bind]
  change _ = ((fun result => (result.1, wordPut before result.2)) <$> first.run (wordCore before)) >>= _
  rw [bind_map_left]
  rfl

theorem wordZoom_map {α β : Type} (function : α → β) (work : StateT (Core n mlSource KemSK P) ProbComp α)
    (before : WordState n mlSource KemSK P) :
    (wordZoom (function <$> work)).run before = (fun result => (function result.1, result.2)) <$> (wordZoom work).run before := by
  change (fun result => (result.1, wordPut before result.2)) <$> (function <$> work).run (wordCore before) =
    (fun result => (function result.1, result.2)) <$> ((fun result => (result.1, wordPut before result.2)) <$> work.run (wordCore before))
  rw [StateT.run_map, Functor.map_map, Functor.map_map]

private theorem rootCoins_map {α β : Type} (function : α → β) (work : ProbComp α) :
    rootCoins (function <$> work) = function <$> rootCoins work := OracleComp.liftComp_map RootSpec work function

private theorem rootCoins_zoom_map {α β : Type} (function : α → β) (work : StateT (Core n mlSource KemSK P) ProbComp α)
    (before : WordState n mlSource KemSK P) :
    rootCoins ((wordZoom (function <$> work)).run before) =
      (fun result => (function result.1, result.2)) <$> rootCoins ((wordZoom work).run before) := by
  rw [wordZoom_map, rootCoins_map]

private theorem typed_map {S β : Type} {κ : Type} {spec : OracleSpec κ}
    (outer : QueryImpl spec (StateT S (OracleComp RootSpec))) (handler : QueryImpl RegistrationNativeRawAdapter.TypedSpec (OracleComp spec))
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (function : RegistrationNativeRawAdapter.TypedSpec.Range query → β) (before : S) :
    (simulateQ outer (simulateQ handler (function <$> (liftM (RegistrationNativeRawAdapter.TypedSpec.query query) :
      OracleComp RegistrationNativeRawAdapter.TypedSpec _)))).run before =
      (fun result => (function result.1, result.2)) <$> (simulateQ outer (handler query)).run before := by
  rw [simulateQ_map, simulateQ_map, StateT.run_map]
  simp only [simulateQ_spec_query]

/-- Leafwise zoomed interpreters give a zoomed interpretation of every program. -/
theorem simulate_zoom {κ α : Type} {spec : OracleSpec κ} (outer : QueryImpl spec (StateT (WordState n mlSource KemSK P) ProbComp))
    (inner : QueryImpl spec (StateT (Core n mlSource KemSK P) ProbComp))
    (step : ∀ query before, (outer query).run before = (wordZoom (inner query)).run before)
    (work : OracleComp spec α) (before : WordState n mlSource KemSK P) :
    (simulateQ outer work).run before = (wordZoom (simulateQ inner work)).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, step]
    simp only [ih, wordZoom_bind]

abbrev Frontend (κ : Type) (spec : OracleSpec κ) (mlSource : RegistrationNativeMldsa.Source) (V : Type) :=
  StateT (RegistrationNativeBeaconFrontend.State mlSource)
    (StateT (RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) (OracleComp spec)) V

private noncomputable def block {κ V R : Type} {spec : OracleSpec κ}
    (handler : QueryImpl spec (OracleComp (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Spec n mlSource E KemSK)))
    (work : Frontend κ spec mlSource V) (finish : V → R) :
    OracleComp (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Spec n mlSource E KemSK) R := do
  let before ← simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get
  let result ← simulateQ handler ((work.run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.server.world))
  let reached ← simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get
  simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (RegistrationNativeKemServerInterface.put
    { reached with
      beacons := result.1.2
      server := { reached.server with world := RegistrationWorldAgreementCompiler.join result.2 reached.server.world.world.1 } })
  pure (finish result.1.1)

/-- The Beacon frontend wrapper on the quiet coordinates: the same masked read, frontend run on the owners and erased World, masked reread, re-join and masked write as `RegistrationNativeKemBeaconCompiler.beacon` and `ArchivalKemBundle.program`. -/
noncomputable def coreBlock {κ V R : Type} {spec : OracleSpec κ}
    (handler : QueryImpl spec (StateT (Core n mlSource KemSK P) ProbComp))
    (work : Frontend κ spec mlSource V) (finish : V → R) : StateT (Core n mlSource KemSK P) ProbComp R := fun c => do
  let result ← (simulateQ handler (((work.run (maskCore c).beacons).run
    (RegistrationWorldAgreementCompiler.erase (maskCore c).world)))).run (maskCore c)
  pure (finish result.1.1.1, maskCore { maskCore result.2 with
    beacons := result.1.1.2
    world := RegistrationWorldAgreementCompiler.join result.1.2 (maskCore result.2).world.world.1 })

section Concrete
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- The actual Server-role primitive leaf on the World auxiliary coordinate, with the uniform mask. -/
noncomputable def primitiveCore (query : RegistrationNativeKemInterface.OtherSpec.Domain) :
    StateT (Core n mlSource KemSK P) ProbComp (RegistrationNativeKemInterface.OtherSpec.Range query) := fun c =>
  (fun result => (result.1, { c with world := maskLocal { c.world with auxiliary := result.2 } })) <$>
    (RegistrationNativeKemBackend.serverOther setup checks representation created.seed query).run c.world.auxiliary

/-- The actual early private KEM provider on the provider coordinate. -/
noncomputable def providerCore (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain) :
    StateT (Core n mlSource KemSK P) ProbComp ((RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query) := fun c =>
  (fun result => (result.1, { c with provider := result.2 })) <$>
    (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge query).run c.provider

/-- The Beacon frontend leaf interpreter on the quiet coordinates. Decapsulation and encapsulation are unreachable stubs: the literal certificates of every quiet callback exclude them, and the Codex literal compiler interprets them identically. -/
noncomputable def trustedCore : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) (StateT (Core n mlSource KemSK P) ProbComp)
  | .inl query => worldCore query
  | .inr (.inl query) => primitiveCore setup checks representation created query
  | .inr (.inr (.inl .create)) => providerCore setup selected pairs publicKey challenge (.inr (.inl .create))
  | .inr (.inr (.inl (.reveal handle))) => providerCore setup selected pairs publicKey challenge (.inr (.inl (.reveal handle)))
  | .inr (.inr (.inl (.decapsulate _ _))) => pure none
  | .inr (.inr (.inr _)) => pure (zeroCiphertext, zeroSecret)

variable [primitive : AdapterSealPrimitive.Operations]
variable (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) (exposed : Bool)

/-- The platform writer leaf. -/
noncomputable def writerCore (query : (AdapterRegistrationWriterRequestMonad.Spec E).Domain) :
    StateT (Core n mlSource KemSK P) ProbComp ((AdapterRegistrationWriterRequestMonad.Spec E).Range query) := fun c =>
  (fun result => (result.1, { c with platform := result.2 })) <$> (writer query).run c.platform

/-- An ordinary guarded record World program on the record World and platform, followed by the uniform mask. -/
noncomputable def recordWorld {V : Type} (work : RegistrationNativePlatformOrdinaryWorld.M n P V) :
    StateT (Core n mlSource KemSK P) ProbComp V := fun c =>
  (fun result => (result.1.1,
      { c with
          world := maskLocal { c.world with world := (result.1.2, c.world.world.2) }
          platform := result.2 })) <$>
    (work.run c.world.world.1).run c.platform

/-- The actual Current record send (`RegistrationNativePlatformOrdinaryKemHandler.record` followed by the uniform mask) on the quiet coordinates; Beacon sends read the owner table. -/
noncomputable def recordCore (query : PqxdhRecordLiftInterface.RecordQuery) :
    StateT (Core n mlSource KemSK P) ProbComp ((PqxdhRecordLiftInterface.RecordSpec .O).Range query) :=
  match query with
  | .inl query => recordWorld (RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire)
      reserveFrame route (.inr (.inr (.inl query))))
  | .inr (owner, .inl plaintext) => fun c => match c.beacons[owner]? with
      | none => pure (none, maskCore c)
      | some selected => recordWorld (RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire)
          reserveFrame route (.inr (.inr (.inr (selected.worldOwner, .inl plaintext))))) c
  | .inr (owner, .inr raw) => fun c => match c.beacons[owner]? with
      | none => pure (.None, maskCore c)
      | some selected => recordWorld (RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire)
          reserveFrame route (.inr (.inr (.inr (selected.worldOwner, .inr raw))))) c

local notation "amb" => RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient setup checks wire route representation
  created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

private theorem ambient_old (query : (RegistrationNativeKemServerInterface.Ambient n mlSource).Domain)
    (before : RegistrationNativeKemServerState.State n mlSource × P) :
    (amb (.inl query)).run before = (fun result => (result.1, (result.2, before.2))) <$>
      (RegistrationNativeKemServerInterface.other setup (RegistrationNativeWire.ledgerCodec wire) checks route mlSource.verify
        representation created query).run before.1 := rfl

private theorem ambient_current (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain)
    (before : RegistrationNativeKemServerState.State n mlSource × P) :
    (amb (.inr query)).run before = (RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService setup wire route created credential view failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer query)).run before := rfl

private theorem trusted_frame (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain) (before : WordState n mlSource KemSK P) :
    (simulateQ (kem setup amb selected pairs publicKey challenge exposed)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (RegistrationNativeKemBeaconCompiler.trusted query))).run before =
      (wordZoom (trustedCore setup checks representation created selected pairs publicKey challenge query)).run before := by
  rcases query with query | (query | ((create | decapsulate | reveal) | key))
  · simp only [RegistrationNativeKemBeaconCompiler.trusted, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old]
    rw [kem_ambient, ambient_old]
    simp only [RegistrationNativeKemServerInterface.other, trustedCore, wordZoom, worldCore, StateT.run, Functor.map_map]
    rfl
  · simp only [RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old]
    rw [kem_ambient, ambient_old]
    simp only [RegistrationNativeKemServerInterface.other, trustedCore, wordZoom, primitiveCore, StateT.run, Functor.map_map]
    rfl
  · simp only [RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old]
    rw [kem_create]
    simp only [trustedCore, wordZoom, providerCore, StateT.run, Functor.map_map]
    rfl
  · rfl
  · simp only [RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old]
    rw [kem_reveal]
    simp only [trustedCore, wordZoom, providerCore, StateT.run, Functor.map_map]
    rfl
  · rfl

private theorem kem_get (before : WordState n mlSource KemSK P) :
    (simulateQ (kem setup amb selected pairs publicKey challenge exposed)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old RegistrationNativeKemServerInterface.get)).run before =
      pure (RegistrationNativeKemServerState.mask before.1.1, ((RegistrationNativeKemServerState.mask before.1.1, before.1.2), before.2)) := by
  simp only [RegistrationNativeKemServerInterface.get, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old]
  rw [kem_ambient, ambient_old]
  rfl

private theorem kem_put (next : RegistrationNativeKemServerState.State n mlSource) (before : WordState n mlSource KemSK P) :
    (simulateQ (kem setup amb selected pairs publicKey challenge exposed)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (RegistrationNativeKemServerInterface.put next))).run before =
      pure ((), ((RegistrationNativeKemServerState.mask next, before.1.2), before.2)) := by
  simp only [RegistrationNativeKemServerInterface.put, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old]
  rw [kem_ambient, ambient_old]
  rfl

private theorem block_frame {κ V R : Type} {spec : OracleSpec κ}
    (handler : QueryImpl spec (OracleComp (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Spec n mlSource E KemSK)))
    (handlerCore : QueryImpl spec (StateT (Core n mlSource KemSK P) ProbComp))
    (step : ∀ query before, (simulateQ (kem setup amb selected pairs publicKey challenge exposed) (handler query)).run before =
      (wordZoom (handlerCore query)).run before)
    (work : Frontend κ spec mlSource V) (finish : V → R) (before : WordState n mlSource KemSK P) :
    (simulateQ (kem setup amb selected pairs publicKey challenge exposed) (block handler work finish)).run before =
      (wordZoom (coreBlock handlerCore work finish)).run before := by
  simp only [block, simulateQ_bind, simulateQ_pure, StateT.run_bind, kem_get, pure_bind]
  rw [← QueryImpl.simulateQ_compose, simulate_zoom (kem setup amb selected pairs publicKey challenge exposed ∘ₛ handler) handlerCore step]
  simp only [kem_put, StateT.run_pure, pure_bind]
  simp only [wordZoom, coreBlock, StateT.run, bind_map_left, map_bind, map_pure]
  rfl

omit primitive in
private theorem pack_run {S V : Type} (work : StateT S (StateT P ProbComp) V) (before : S × P) :
    (RegistrationNativePlatformPackedState.pack work).run before =
      (fun result => (result.1.1, (result.1.2, result.2))) <$> (work.run before.1).run before.2 := rfl

omit primitive in
private theorem liftT_run {S V : Type} (work : StateT P ProbComp V) (state : S) (platform : P) :
    ((StateT.lift work : StateT S (StateT P ProbComp) V).run state).run platform =
      (fun result => ((result.1, state), result.2)) <$> work.run platform := by
  rw [StateT.run_lift, StateT.run_bind]
  simp only [StateT.run_pure, bind_pure_comp]

omit primitive in
private theorem map_run {V W : Type} (function : V → W) (work : StateT P ProbComp V) (platform : P) :
    (function <$> work).run platform = (fun result => (function result.1, result.2)) <$> work.run platform := by
  rw [StateT.run_map]

omit primitive in
private theorem wordZoom_run {V : Type} (work : StateT (Core n mlSource KemSK P) ProbComp V) (before : WordState n mlSource KemSK P) :
    (wordZoom work).run before = (fun result => (result.1, wordPut before result.2)) <$> work.run (wordCore before) := rfl

private theorem writer_frame (query : (AdapterRegistrationWriterRequestMonad.Spec E).Domain) (before : WordState n mlSource KemSK P) :
    (simulateQ (kem setup amb selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalKemInterface.current (.writer query))).run before =
      (wordZoom (writerCore writer query)).run before := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.current, simulateQ_spec_query]
  rw [kem_ambient, ambient_current, pack_run]
  change (fun result => (result.1, (result.2, before.2))) <$> ((fun result => (result.1.1, (result.1.2, result.2))) <$>
    ((StateT.lift (writer query) : StateT (RegistrationNativeKemServerState.State n mlSource) (StateT P ProbComp) _).run before.1.1).run before.1.2) = _
  rw [liftT_run, wordZoom_run]
  change _ = _ <$> ((fun result => (result.1, { wordCore before with platform := result.2 })) <$> (writer query).run before.1.2)
  simp only [Functor.map_map]
  rfl

private theorem record_frame (query : PqxdhRecordLiftInterface.RecordQuery) (before : WordState n mlSource KemSK P) :
    (simulateQ (kem setup amb selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalKemInterface.current (.record query))).run before =
      (wordZoom (recordCore setup wire route reserveFrame query)).run before := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.current, simulateQ_spec_query]
  rw [kem_ambient, ambient_current, pack_run, wordZoom_run]
  change (fun result => (result.1, (result.2, before.2))) <$> ((fun result => (result.1.1, (result.1.2, result.2))) <$>
    ((Prod.map id RegistrationNativeKemServerState.mask <$>
      (RegistrationNativePlatformOrdinaryKemHandler.record setup wire reserveFrame route query).run before.1.1).run before.1.2)) = _
  rw [map_run]
  rcases query with query | ⟨owner, plaintext | raw⟩
  · change _ <$> (_ <$> (_ <$> ((fun result => (result.1, RegistrationNativeKemCountedTrusted.withWorld before.1.1 result.2)) <$>
      (RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire)
        reserveFrame route (.inr (.inr (.inl query)))).run before.1.1.server.world.world.1).run before.1.2)) =
      (fun result => (result.1, wordPut before result.2)) <$> ((fun result => (result.1.1,
        { wordCore before with
            world := maskLocal { (wordCore before).world with world := (result.1.2, (wordCore before).world.world.2) }
            platform := result.2 })) <$>
        ((RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire)
          reserveFrame route (.inr (.inr (.inl query)))).run before.1.1.server.world.world.1).run before.1.2)
    rw [map_run]
    simp only [Functor.map_map]
    rfl
  · cases found : before.1.1.beacons[owner]? with
    | none =>
      have source : (RegistrationNativePlatformOrdinaryKemHandler.record setup wire reserveFrame route (.inr (owner, .inl plaintext))).run before.1.1 =
          pure (none, before.1.1) := by
        simp only [RegistrationNativePlatformOrdinaryKemHandler.record, StateT.run, found]
      have target : (recordCore setup wire route reserveFrame (.inr (owner, .inl plaintext))).run (wordCore before) =
          pure (none, maskCore (wordCore before)) := by
        simp only [recordCore, StateT.run, wordCore, found]
      rw [source, target, StateT.run_pure]
      simp only [map_pure]
      rfl
    | some chosen =>
      have source : (RegistrationNativePlatformOrdinaryKemHandler.record setup wire reserveFrame route (.inr (owner, .inl plaintext))).run before.1.1 =
          (fun result => (result.1, RegistrationNativeKemCountedTrusted.withWorld before.1.1 result.2)) <$>
            (RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire) reserveFrame route
              (.inr (.inr (.inr (chosen.worldOwner, .inl plaintext))))).run before.1.1.server.world.world.1 := by
        simp only [RegistrationNativePlatformOrdinaryKemHandler.record, StateT.run, found]
        rfl
      have target : (recordCore setup wire route reserveFrame (.inr (owner, .inl plaintext))).run (wordCore before) =
          (recordWorld (RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire) reserveFrame route
              (.inr (.inr (.inr (chosen.worldOwner, .inl plaintext)))))).run (wordCore before) := by
        simp only [recordCore, StateT.run, wordCore, found]
      rw [source, target, map_run]
      change _ = _ <$> ((fun result => (result.1.1,
        { wordCore before with
            world := maskLocal { (wordCore before).world with world := (result.1.2, (wordCore before).world.world.2) }
            platform := result.2 })) <$>
        ((RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire)
          reserveFrame route (.inr (.inr (.inr (chosen.worldOwner, .inl plaintext))))).run before.1.1.server.world.world.1).run before.1.2)
      simp only [Functor.map_map]
      rfl
  · cases found : before.1.1.beacons[owner]? with
    | none =>
      have source : (RegistrationNativePlatformOrdinaryKemHandler.record setup wire reserveFrame route (.inr (owner, .inr raw))).run before.1.1 =
          pure (.None, before.1.1) := by
        simp only [RegistrationNativePlatformOrdinaryKemHandler.record, StateT.run, found]
      have target : (recordCore setup wire route reserveFrame (.inr (owner, .inr raw))).run (wordCore before) =
          pure (.None, maskCore (wordCore before)) := by
        simp only [recordCore, StateT.run, wordCore, found]
      rw [source, target, StateT.run_pure]
      simp only [map_pure]
      rfl
    | some chosen =>
      have source : (RegistrationNativePlatformOrdinaryKemHandler.record setup wire reserveFrame route (.inr (owner, .inr raw))).run before.1.1 =
          (fun result => (result.1, RegistrationNativeKemCountedTrusted.withWorld before.1.1 result.2)) <$>
            (RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire) reserveFrame route
              (.inr (.inr (.inr (chosen.worldOwner, .inr raw))))).run before.1.1.server.world.world.1 := by
        simp only [RegistrationNativePlatformOrdinaryKemHandler.record, StateT.run, found]
        rfl
      have target : (recordCore setup wire route reserveFrame (.inr (owner, .inr raw))).run (wordCore before) =
          (recordWorld (RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire) reserveFrame route
              (.inr (.inr (.inr (chosen.worldOwner, .inr raw)))))).run (wordCore before) := by
        simp only [recordCore, StateT.run, wordCore, found]
      rw [source, target, map_run]
      change _ = _ <$> ((fun result => (result.1.1,
        { wordCore before with
            world := maskLocal { (wordCore before).world with world := (result.1.2, (wordCore before).world.world.2) }
            platform := result.2 })) <$>
        ((RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire)
          reserveFrame route (.inr (.inr (.inr (chosen.worldOwner, .inr raw))))).run before.1.1.server.world.world.1).run before.1.2)
      simp only [Functor.map_map]
      rfl

/-- The Init bundle leaf interpreter: Beacon frontend leaves and platform writer leaves. -/
noncomputable def bundleCore : QueryImpl (RegistrationNativePlatformGenericBundle.Spec E n KemSK) (StateT (Core n mlSource KemSK P) ProbComp)
  | .inl query => trustedCore setup checks representation created selected pairs publicKey challenge query
  | .inr query => writerCore writer query

omit primitive in
private theorem beacon_block {V : Type} (work : RegistrationNativeBeaconFrontend.M n KemSK mlSource RegistrationServerRoleBackend.State V) :
    simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (RegistrationNativeKemBeaconCompiler.beacon work) =
      block (E := E) (RegistrationNativePlatformPublicAdapterArchivalKemInterface.old ∘ₛ RegistrationNativeKemBeaconCompiler.trusted) work id := by
  simp only [RegistrationNativeKemBeaconCompiler.beacon, block, simulateQ_bind, simulateQ_pure, QueryImpl.simulateQ_compose]
  rfl

private theorem beacon_frame {V : Type} (work : RegistrationNativeBeaconFrontend.M n KemSK mlSource RegistrationServerRoleBackend.State V)
    (before : WordState n mlSource KemSK P) :
    (simulateQ (kem setup amb selected pairs publicKey challenge exposed)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old (RegistrationNativeKemBeaconCompiler.beacon work))).run before =
      (wordZoom (coreBlock (trustedCore setup checks representation created selected pairs publicKey challenge) work id)).run before := by
  rw [beacon_block]
  exact block_frame setup checks representation created selected pairs publicKey challenge wire route credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer exposed _ _
    (fun query state => trusted_frame setup checks representation created selected pairs publicKey challenge wire route credential view
      failure allocation reserveRegistration reservePeer reserveFrame erased helper writer exposed query state) work id before

omit primitive in
private theorem bundle_block (index : Nat) :
    RegistrationNativePlatformPublicAdapterArchivalKemBundle.program (n := n) (source := mlSource) (E := E) setup index =
      block RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler (RegistrationNativePlatformGenericBundle.program E setup mlSource index)
        (fun result => do let optional ← result; .ok (optional.map TranscriptAuthParts.absSlice)) := rfl

private theorem bundle_frame (index : Nat) (before : WordState n mlSource KemSK P) :
    (simulateQ (kem setup amb selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalKemBundle.program (n := n) (source := mlSource) (E := E) setup index)).run before =
      (wordZoom (coreBlock (bundleCore setup checks representation created selected pairs publicKey challenge writer)
        (RegistrationNativePlatformGenericBundle.program E setup mlSource index)
        (fun result => do let optional ← result; .ok (optional.map TranscriptAuthParts.absSlice)))).run before := by
  rw [bundle_block]
  refine block_frame setup checks representation created selected pairs publicKey challenge wire route credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer exposed
    RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler _ ?_ _ _ before
  intro query state
  rcases query with query | query
  · exact trusted_frame setup checks representation created selected pairs publicKey challenge wire route credential view
      failure allocation reserveRegistration reservePeer reserveFrame erased helper writer exposed query state
  · exact writer_frame setup checks representation created selected pairs publicKey challenge wire route credential view
      failure allocation reserveRegistration reservePeer reserveFrame erased helper writer exposed query state

end Concrete

section Typed
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := mlSource) (E := E)) (StateT (Native (n := n) (source := mlSource) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (wire : RegistrationNativeWire.Wire)

private theorem handler_literal (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordTyped.LiteralCallback query) :
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := mlSource) (E := E) setup checks wire query =
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire query)
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks wire query allowed) := by
  rcases query with coin | command
  · rfl
  · cases command <;> first | exact False.elim allowed | rfl

private theorem typed_kem (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordTyped.LiteralCallback query)
    (embedded : RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := mlSource) (E := E) setup checks wire query =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler setup checks wire query))
    (before : WordState n mlSource KemSK P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire query)).run before =
      rootCoins ((simulateQ (kem setup ambient selected pairs publicKey challenge exposed)
        (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler setup checks wire query)).run before) := by
  rw [handler_literal setup checks wire query allowed, family_literal, embedded, ← QueryImpl.simulateQ_compose]
  rfl

private theorem typed_hmac (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes) (before : WordState n mlSource KemSK P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire (.inr (.hmac key message)))).run before =
      rootCoins (pure (setup.hmac.eval key message, before)) := by
  rw [handler_literal setup checks wire (.inr (.hmac key message)) trivial, family_literal]
  rfl

end Typed

/-- Low queries other than Accept, Build and Finish. -/
def QuietQuery : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain → Prop
  | .inl (.inr (.accept _)) => False
  | .inl (.inr (.build _ _)) => False
  | .inl (.inr (.finish _ _)) => False
  | _ => True

section Quiet
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The root-free body of every quiet low callback on the quiet coordinates, with the actual raw parsing. -/
noncomputable def coreQuiet : (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) → QuietQuery query →
    StateT (Core n mlSource KemSK P) ProbComp (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
  | .inl (.inl coin), _ => worldCore (.inl coin)
  | .inl (.inr (.create edPin mlPin keyId)), _ =>
      match PqxdhDeploymentInterface.parsePin (TranscriptAuthParts.absSlice edPin),
        RegistrationNativeWire.parseMldsaPin (TranscriptAuthParts.absSlice mlPin) with
      | some edPin, some mlPin => RegistrationNativeRawAdapter.resultOption <$>
          coreBlock (trustedCore setup checks representation created selected pairs publicKey challenge)
            (RegistrationNativeBeaconFrontend.create setup mlSource edPin mlPin keyId) id
      | _, _ => pure none
  | .inl (.inr (.bundle owner)), _ => RegistrationNativeRawAdapter.resultOption <$>
      coreBlock (bundleCore setup checks representation created selected pairs publicKey challenge writer)
        (RegistrationNativePlatformGenericBundle.program E setup mlSource owner)
        (fun result => do let optional ← result; .ok (optional.map TranscriptAuthParts.absSlice))
  | .inl (.inr (.accept _)), rootFree => False.elim rootFree
  | .inl (.inr (.build _ _)), rootFree => False.elim rootFree
  | .inl (.inr (.finish _ _)), rootFree => False.elim rootFree
  | .inl (.inr (.hmac key message)), _ => pure (setup.hmac.eval key message)
  | .inl (.inr (.hash bytes)), _ => worldCore (.inr (.hash bytes))
  | .inl (.inr (.serverSend keyId plaintext)), _ =>
      recordCore setup wire route reserveFrame (.inl (.inl (TranscriptAuthParts.absSlice plaintext, keyId)))
  | .inl (.inr (.serverRaw raw)), _ => recordCore setup wire route reserveFrame (.inl (.inr (TranscriptAuthParts.absSlice raw)))
  | .inl (.inr (.beaconSend owner plaintext)), _ =>
      recordCore setup wire route reserveFrame (.inr (owner, .inl (TranscriptAuthParts.absSlice plaintext)))
  | .inl (.inr (.beaconRaw owner raw)), _ =>
      recordCore setup wire route reserveFrame (.inr (owner, .inr (TranscriptAuthParts.absSlice raw)))
  | .inr (.serverSend keyId bytes _), _ => recordCore setup wire route reserveFrame (.inl (.inl (bytes, keyId)))
  | .inr (.beaconSend owner bytes _), _ => recordCore setup wire route reserveFrame (.inr (owner, .inl bytes))

/-- The root-free quiet callback on the complete entry state. It runs `coreQuiet` on the World, owner, parsed-Accept, platform and provider coordinates and leaves the root-reference frontend, the entry table and the in-flight keys unchanged. -/
noncomputable def quietLocal (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query) :
    StateT (State n mlSource KemSK P) ProbComp (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) :=
  entryZoom (coreQuiet setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer query rootFree)

/-- The quiet callback over the entry oracle. It is the lift of `quietLocal` and issues only coin queries. -/
noncomputable def quiet (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query) :
    StateT (State n mlSource KemSK P) (OracleComp RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.EntrySpec)
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) := fun before =>
  OracleComp.liftComp ((quietLocal setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
    query rootFree).run before) RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.EntrySpec

variable (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp)) (selectedAccept : Nat)

local notation "amb" => RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient setup checks wire route representation
  created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

omit primitive in
private theorem service_low (ambient : QueryImpl (Ambient (n := n) (source := mlSource) (E := E)) (StateT (Native (n := n) (source := mlSource) (P := P)) ProbComp))
    (ordinal : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : WordState n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey challenge selectedAccept
      (.inl (ordinal, query))).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge
        (decide (ordinal = selectedAccept))) (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks query)).run before := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word,
    QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalWordClient.word, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed]

omit primitive in
private theorem coreQuiet_create (edPin mlPin : Slice U8) (keyId : U64) (rootFree : QuietQuery (.inl (.inr (.create edPin mlPin keyId)))) :
    coreQuiet (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) setup checks representation created selected pairs publicKey challenge
      wire route reserveFrame writer (.inl (.inr (.create edPin mlPin keyId))) rootFree =
      match PqxdhDeploymentInterface.parsePin (TranscriptAuthParts.absSlice edPin),
        RegistrationNativeWire.parseMldsaPin (TranscriptAuthParts.absSlice mlPin) with
      | some edPin, some mlPin => RegistrationNativeRawAdapter.resultOption <$>
          coreBlock (trustedCore setup checks representation created selected pairs publicKey challenge)
            (RegistrationNativeBeaconFrontend.create setup mlSource edPin mlPin keyId) id
      | _, _ => pure none := rfl

omit primitive in
private theorem coreQuiet_bundle (owner : Nat) (rootFree : QuietQuery (.inl (.inr (.bundle owner)))) :
    coreQuiet (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) setup checks representation created selected pairs publicKey challenge
      wire route reserveFrame writer (.inl (.inr (.bundle owner))) rootFree =
      RegistrationNativeRawAdapter.resultOption <$>
        coreBlock (bundleCore setup checks representation created selected pairs publicKey challenge writer)
          (RegistrationNativePlatformGenericBundle.program E setup mlSource owner)
          (fun result => do let optional ← result; .ok (optional.map TranscriptAuthParts.absSlice)) := rfl

omit primitive in
private theorem kemTyped_create (cwire : RegistrationNativeWire.Wire) (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler (n := n) (source := mlSource) (E := E) setup checks cwire
      (.inr (.create edPin mlPin keyId)) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (RegistrationNativeKemBeaconCompiler.beacon (RegistrationNativeBeaconFrontend.create setup mlSource edPin mlPin keyId)) := rfl

omit primitive in
private theorem kemTyped_bundle (cwire : RegistrationNativeWire.Wire) (owner : Nat) :
    RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler (n := n) (source := mlSource) (E := E) setup checks cwire (.inr (.bundle owner)) =
      RegistrationNativePlatformPublicAdapterArchivalKemBundle.program setup owner := rfl

/-- For every Codex Word state, the actual Codex low callback of every quiet query under the indexed archival service with the concrete Current ambient is the root-coin lift of the zoomed root-free body. -/
theorem codex_quiet (ordinal : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query)
    (before : WordState n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks amb selected pairs publicKey challenge selectedAccept
      (.inl (ordinal, query))).run before =
      rootCoins ((wordZoom (coreQuiet setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer
        query rootFree)).run before) := by
  rw [service_low]
  rcases query with (coin | command) | refused
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
    rw [typed_kem setup checks amb selected pairs publicKey challenge _ _ (.inl coin) trivial rfl]
    exact congrArg rootCoins (trusted_frame setup checks representation created selected pairs publicKey challenge wire route credential view
      failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _ (.inl (.inl coin)) before)
  · cases command with
    | accept raw => exact False.elim rootFree
    | build session payload => exact False.elim rootFree
    | finish owner raw => exact False.elim rootFree
    | hmac key message =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
      rw [typed_hmac]
      rfl
    | hash bytes =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
      rw [typed_kem setup checks amb selected pairs publicKey challenge _ _ (.inr (.hash bytes)) trivial rfl]
      exact congrArg rootCoins (trusted_frame setup checks representation created selected pairs publicKey challenge wire route credential view
        failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _ (.inl (.inr (.hash bytes))) before)
    | serverSend keyId plaintext =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
      rw [typed_kem setup checks amb selected pairs publicKey challenge _ _ (.inr (.serverSend _ _)) trivial rfl]
      exact congrArg rootCoins (record_frame setup checks representation created selected pairs publicKey challenge wire route credential view
        failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _ _ before)
    | serverRaw raw =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
      rw [typed_kem setup checks amb selected pairs publicKey challenge _ _ (.inr (.serverRaw _)) trivial rfl]
      exact congrArg rootCoins (record_frame setup checks representation created selected pairs publicKey challenge wire route credential view
        failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _ _ before)
    | beaconSend owner plaintext =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
      rw [typed_kem setup checks amb selected pairs publicKey challenge _ _ (.inr (.beaconSend _ _)) trivial rfl]
      exact congrArg rootCoins (record_frame setup checks representation created selected pairs publicKey challenge wire route credential view
        failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _ _ before)
    | beaconRaw owner raw =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
      rw [typed_kem setup checks amb selected pairs publicKey challenge _ _ (.inr (.beaconRaw _ _)) trivial rfl]
      exact congrArg rootCoins (record_frame setup checks representation created selected pairs publicKey challenge wire route credential view
        failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _ _ before)
    | create edPin mlPin keyId =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
      rw [coreQuiet_create]
      cases parsedEd : PqxdhDeploymentInterface.parsePin (TranscriptAuthParts.absSlice edPin) with
      | none => simp only [simulateQ_pure]; rfl
      | some edArray =>
        cases parsedMl : RegistrationNativeWire.parseMldsaPin (TranscriptAuthParts.absSlice mlPin) with
        | none => simp only [simulateQ_pure]; rfl
        | some mlArray =>
          dsimp only
          refine (typed_map _ _ (.inr (.create edArray mlArray keyId)) RegistrationNativeRawAdapter.resultOption before).trans ?_
          rw [typed_kem setup checks amb selected pairs publicKey challenge _ _ (.inr (.create edArray mlArray keyId)) trivial rfl,
            kemTyped_create, beacon_frame]
          exact (rootCoins_zoom_map _ _ before).symm
    | bundle owner =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
      refine (typed_map _ _ (.inr (.bundle owner)) RegistrationNativeRawAdapter.resultOption before).trans ?_
      rw [typed_kem setup checks amb selected pairs publicKey challenge _ _ (.inr (.bundle owner)) trivial rfl,
        kemTyped_bundle, bundle_frame]
      exact (rootCoins_zoom_map _ _ before).symm
  · rcases refused with ⟨keyId, bytes, oversized⟩ | ⟨owner, bytes, oversized⟩
    · simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
      rw [typed_kem setup checks amb selected pairs publicKey challenge _ _ (.inr (.serverSend _ _)) trivial rfl]
      exact congrArg rootCoins (record_frame setup checks representation created selected pairs publicKey challenge wire route credential view
        failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _ _ before)
    · simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
      rw [typed_kem setup checks amb selected pairs publicKey challenge _ _ (.inr (.beaconSend _ _)) trivial rfl]
      exact congrArg rootCoins (record_frame setup checks representation created selected pairs publicKey challenge wire route credential view
        failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _ _ before)

omit primitive in
private theorem uniform_lift {α : Type} (work : ProbComp α) (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache) :
    (simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl (rootCoins work)).run cache = (fun result => (result, cache)) <$> work := by
  rw [rootCoins, QueryImpl.simulateQ_liftComp_left_eq_of_apply PqxdhCorrelatedExpandHybrid.uniformImpl
    (fun coin => PqxdhCorrelatedExpandHybrid.uniformImpl (.inl coin)) (fun _ => rfl)]
  induction work using OracleComp.inductionOn generalizing cache with
  | pure value => simp
  | query_bind coin next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    have step : (PqxdhCorrelatedExpandHybrid.uniformImpl (.inl coin)).run cache =
        (fun result => (result, cache)) <$> (liftM (unifSpec.query coin) : ProbComp _) := by
      simp [PqxdhCorrelatedExpandHybrid.uniformImpl, QueryImpl.liftTarget]
    rw [step, bind_map_left]
    exact bind_congr fun result => ih result cache

/-- Exact source equation: for every root map and every Word root history, the restored entry quiet callback is the actual Codex low callback of the indexed archival service on the restored Word state. There is no premise. -/
theorem quiet_source (ordinal : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query)
    (roots : Roots) (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK)) (before : State n mlSource KemSK P) :
    rootCoins (Prod.map id (restore roots history) <$> (quietLocal setup checks representation created selected pairs publicKey challenge wire
      route reserveFrame writer query rootFree).run before) =
      (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks amb selected pairs publicKey challenge selectedAccept
        (.inl (ordinal, query))).run (restore roots history before) := by
  rw [codex_quiet (rootFree := rootFree)]
  exact congrArg rootCoins (restore_frame (coreQuiet setup checks representation created selected pairs publicKey challenge wire route
    reserveFrame writer query rootFree) roots history before)

/-- Under the uniform-root service the Codex quiet callback leaves the root cache unchanged and is the restored entry quiet callback. -/
theorem quiet_uniform (ordinal : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query)
    (roots : Roots) (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK)) (before : State n mlSource KemSK P)
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache) :
    (simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl ((RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks amb
      selected pairs publicKey challenge selectedAccept (.inl (ordinal, query))).run (restore roots history before))).run cache =
      (fun result => (Prod.map id (restore roots history) result, cache)) <$> (quietLocal setup checks representation created selected pairs
        publicKey challenge wire route reserveFrame writer query rootFree).run before := by
  rw [← quiet_source, uniform_lift, Functor.map_map]

omit primitive in
private theorem real_lift {β : Type} (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (work : ProbComp β)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message PqxdhServerAuthKeySchedule.Output) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.realImpl source)
      (OracleComp.liftComp work RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.EntrySpec)).run state =
      (fun result => (result, state)) <$> work := by
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.realImpl source)
    (fun coin => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.realImpl source (.inl coin)) (fun _ => rfl)]
  induction work using OracleComp.inductionOn with
  | pure value => simp
  | query_bind coin next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.realImpl,
      PqxdhRegistrationJointKemSecondEntry.indexed_coin, bind_map_left]
    exact bind_congr fun reply => ih reply

omit primitive in
/-- Under the real entry service the oracle-level quiet callback leaves the entry table and counter unchanged and is `quietLocal`. -/
theorem quiet_real (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (rootFree : QuietQuery query) (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message PqxdhServerAuthKeySchedule.Output) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.realImpl source)
      ((quiet setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer query rootFree).run before)).run state =
      (fun result => (result, state)) <$> (quietLocal setup checks representation created selected pairs publicKey challenge wire route
        reserveFrame writer query rootFree).run before :=
  real_lift source _ state

omit primitive in
/-- Every reachable quiet poststate keeps the root-reference frontend, the entry table and the in-flight keys of the prestate. -/
theorem quiet_frame (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query)
    (before : State n mlSource KemSK P) (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × State n mlSource KemSK P)
    (supported : result ∈ support ((quietLocal setup checks representation created selected pairs publicKey challenge wire route reserveFrame
      writer query rootFree).run before)) :
    result.2.front = before.front ∧ result.2.entries = before.entries ∧ result.2.inFlight = before.inFlight := by
  change result ∈ support ((fun result => (result.1, entryPut before result.2)) <$>
    (coreQuiet setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer query rootFree).run
      (entryCore before)) at supported
  rw [support_map] at supported
  obtain ⟨reached, -, rfl⟩ := supported
  exact ⟨rfl, rfl, rfl⟩

omit primitive in
/-- Every quiet callback preserves the entry invariant on all reachable results. -/
theorem quiet_wellFormed (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query)
    (before : State n mlSource KemSK P) (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × State n mlSource KemSK P)
    (prior : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.WellFormed source hmac memo before)
    (supported : result ∈ support ((quietLocal setup checks representation created selected pairs publicKey challenge wire route reserveFrame
      writer query rootFree).run before)) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.WellFormed source hmac memo result.2 := by
  change result ∈ support ((fun result => (result.1, entryPut before result.2)) <$>
    (coreQuiet setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer query rootFree).run
      (entryCore before)) at supported
  rw [support_map] at supported
  obtain ⟨reached, -, rfl⟩ := supported
  exact prior

omit primitive in
/-- No quiet callback issues an entry value request. -/
theorem quiet_value_free (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query)
    (before : State n mlSource KemSK P) :
    ((quiet setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer query rootFree).run before).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := PqxdhServerAuthKeySchedule.Output)) 0 :=
  IsQueryBoundP.liftComp_subSpec (fun _ => Iff.rfl) (isQueryBoundP_false _ 0)

end Quiet
#guard_full_output_values quiet excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore, RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, RegistrationNativeKemServerInterface.get,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source]
#guard_full_output_values quiet includes [RegistrationNativeBeaconFrontend.create, RegistrationNativePlatformGenericBundle.program,
  RegistrationNativePlatformOrdinaryWorld.guarded, PqxdhRecordLiftWorld.effects, RegistrationNativeSecretWordKemEarly.early,
  RegistrationNativeKemBackend.serverOther, RegistrationNativeKemWorldUniform.mask, RegistrationWorldAgreementCompiler.join]
#guard_full_output_values quietLocal excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore, RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root]
#guard_full_output_values quiet_source includes [codex_quiet, restore_frame, RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict_source,
  RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordPut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordPut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryPut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryPut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordZoom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordZoom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.core_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.core_restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.put_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.put_restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.restore_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.restore_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordCore_put' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordCore_put

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordPut_put' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordPut_put

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordPut_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordPut_core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.worldCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.worldCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordZoom_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordZoom_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordZoom_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.wordZoom_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.simulate_zoom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.simulate_zoom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.coreBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.coreBlock

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.primitiveCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.primitiveCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.providerCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.providerCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.trustedCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.trustedCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.writerCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.writerCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.recordCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.bundleCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.bundleCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.QuietQuery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.QuietQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.coreQuiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.coreQuiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quietLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quietLocal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.codex_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.codex_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_wellFormed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_value_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet_value_free
