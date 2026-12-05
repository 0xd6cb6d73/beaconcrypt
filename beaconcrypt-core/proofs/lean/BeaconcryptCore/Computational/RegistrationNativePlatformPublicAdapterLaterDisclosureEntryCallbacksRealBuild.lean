-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks
/-! Real coupling of the later-disclosure entry Build callback with the Codex Build callback, and the public Codex literal compiler.

The first part re-proves, as public statements without protocol premises, the literal-compiler chain of the archival Codex low callback service (`ArchivalIndexedExpand.service`) that the frozen quiet stage keeps private. `realizeWord` interprets the actual root-server leaves of a literal callback in the candidate-free Word specification, `codex_compile_eq` identifies the Word literal compiler with that interpretation, `codex_lift_run` lifts a leafwise root-coin equation to whole programs, and `codex_family_literal` shows that the Codex Word family runs every literal callback as the root-coin lift of the plain Word interpreter `plain` (ordinary mode family on the ambient and KEM leaves, the zero CTX leaf and the public HMAC). `kem` is the composed interpreter of the typed KEM specification, `codex_kem_ambient` and `codex_kem_current` give its ambient and current Server leaves, `codex_handler_literal` unfolds the Codex typed handler of every literal callback to the compiled root-typed handler, `codex_root_embedded` shows that for every callback other than Accept, Finish and the public HMAC the root-typed handler is the embedded KEM-typed handler, and `codex_typed_kem` and `codex_typed_hmac` combine these into the typed-level root-coin equations. `codex_service_low` unfolds one ordinal-indexed low query of the Codex service to the Word family on the actual raw adapter (`ArchivalWordTyped.free`), and `codex_uniform_lift` shows that under the uniform-root service a root-coin lift leaves the root cache unchanged.

The second part treats Build. `codex_kemTyped_build` is the Build case of the typed KEM handler (`buildReply <$> current (.build ...)`), `codex_kem_build` identifies its current leaf with the lifted actual Current Build (`EntryCallbacksBuild.sourceBuild`, through `sourceBuild_ambient`), and `codex_build` states for every Codex Word state that the Codex low Build of the indexed service is the root-coin lift of the actual Current Build with the source's application conversion and the typed and raw reply projections, with no premise. `family_real_build` proves the per-callback coupling target `EntryCallbacks.FamilyReal` for every Build query: under the real entry service the entry Build is an image of the root-free `buildLocal` run (`build_real`), and under the uniform-root service the Codex Build on the restored Word state is an image of the same run (`codex_build`, `codex_uniform_lift`, and the restoration equation obtained from `build_real_source`), with the same reply, the Word root history and both caches unchanged; the joint relation of the poststates follows from `build_wellFormed`. Its only premise is the joint relation inside `FamilyReal`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild
open PqxdhServerAuthKeySchedule (Output)
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext MlKemSharedSecret)
open PqxdhCorrelatedExpand (RootSpec rootCoins)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State WellFormed restore)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (realImpl)

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

/-- The candidate-free Word specification of the Codex family client. -/
abbrev WordSpec (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (E KemSK : Type) :=
  RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.Spec (n := n) (source := mlSource) (E := E) (KemSK := KemSK)

/-- The actual root-server specification of the typed callbacks. -/
abbrev ActualSpec (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (E KemSK : Type) :=
  RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := mlSource) (E := E) (KemSK := KemSK)

/-- The literal realization of the actual root-server leaves in the candidate-free Word specification: ambient, KEM create and reveal leaves are forwarded, the public HMAC is forwarded, the zero CTX leaf answers `None`, and decapsulation and encapsulation (excluded by every literal certificate) are unreachable stubs. -/
noncomputable def realizeWord : QueryImpl (ActualSpec n mlSource E KemSK) (OracleComp (WordSpec n mlSource E KemSK))
  | .inl (.inl query) => (WordSpec n mlSource E KemSK).query (.inl query)
  | .inl (.inr (.inl .create)) => (WordSpec n mlSource E KemSK).query (.inr (.inl (.inl (.inr (.inl .create)))))
  | .inl (.inr (.inl (.reveal handle))) =>
      (WordSpec n mlSource E KemSK).query (.inr (.inl (.inl (.inr (.inl (.reveal handle))))))
  | .inl (.inr (.inl (.decapsulate _ _))) => pure none
  | .inl (.inr (.inr _)) =>
      pure ((List.Vector.replicate 1088 0 : MlKem768Ciphertext), (List.Vector.replicate 32 0 : MlKemSharedSecret))
  | .inr (.inl _) => pure .None
  | .inr (.inr query) => (WordSpec n mlSource E KemSK).query (.inr (.inr query))

/-- The Word literal compiler is the literal realization of the actual root-server leaves. -/
theorem codex_compile_eq {α : Type} (work : OracleComp (ActualSpec n mlSource E KemSK) α)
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

/-- A leafwise root-coin equation between two stateful interpreters lifts to every program. -/
theorem codex_lift_run {κ S α : Type} {spec : OracleSpec κ} (outer : QueryImpl spec (StateT S (OracleComp RootSpec)))
    (inner : QueryImpl spec (StateT S ProbComp)) (step : ∀ query before, (outer query).run before = rootCoins ((inner query).run before))
    (work : OracleComp spec α) (before : S) :
    (simulateQ outer work).run before = rootCoins ((simulateQ inner work).run before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, step, rootCoins, OracleComp.liftComp_bind]
    exact bind_congr fun result => ih result.1 result.2

/-- The root-coin lift commutes with mapping. -/
theorem codex_rootCoins_map {α β : Type} (function : α → β) (work : ProbComp α) :
    rootCoins (function <$> work) = function <$> rootCoins work := OracleComp.liftComp_map RootSpec work function

/-- Under the uniform-root service a root-coin lift answers only coins and leaves the root cache unchanged. -/
theorem codex_uniform_lift {α : Type} (work : ProbComp α) (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache) :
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

section Codex
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ambient : QueryImpl (Ambient (n := n) (source := mlSource) (E := E)) (StateT (Native (n := n) (source := mlSource) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
  (exposed : Bool)

/-- The plain Word interpreter: the ordinary mode family on the ambient and KEM leaves, the zero CTX leaf and the public HMAC. -/
noncomputable def plain : QueryImpl (WordSpec n mlSource E KemSK)
    (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) ProbComp)
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed (.inl query)
  | .inr (.inl (.inl query)) => RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed (.inr query)
  | .inr (.inl (.inr _)) => pure .None
  | .inr (.inr query) => pure (setup.hmac.eval query.1 query.2)

/-- On every realized actual leaf the Codex Word family is the root-coin lift of the plain Word interpreter. -/
theorem codex_family_realize (query : (ActualSpec n mlSource E KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed)
      (realizeWord query)).run before =
      rootCoins ((simulateQ (plain setup ambient selected pairs publicKey challenge exposed) (realizeWord query)).run before) := by
  rcases query with ((ambientQuery | ((create | decapsulate | reveal) | key)) | (request | hmacQuery))
  all_goals simp only [realizeWord, simulateQ_spec_query, simulateQ_pure]
  all_goals first
    | exact id_map _
    | rfl

/-- The Codex Word family runs every compiled literal callback as the root-coin lift of the plain Word interpreter after the literal realization. -/
theorem codex_family_literal {α : Type} (work : OracleComp (ActualSpec n mlSource E KemSK) α)
    (allowed : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (KemSK := KemSK)))
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile work allowed)).run before =
      rootCoins ((simulateQ (plain setup ambient selected pairs publicKey challenge exposed ∘ₛ realizeWord) work).run before) := by
  rw [codex_compile_eq, ← QueryImpl.simulateQ_compose]
  exact codex_lift_run _ _ (codex_family_realize setup ambient selected pairs publicKey challenge exposed) work before

/-- The composed interpreter of the typed KEM specification on the complete Word state. -/
noncomputable def kem : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Spec n mlSource E KemSK)
    (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) ProbComp) :=
  (plain setup ambient selected pairs publicKey challenge exposed ∘ₛ realizeWord) ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed

/-- An ambient leaf of the typed KEM interpreter runs the ambient on the Native/platform coordinate and keeps the Word pool. -/
theorem codex_kem_ambient (query : (Ambient (n := n) (source := mlSource) (E := E)).Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) :
    (kem setup ambient selected pairs publicKey challenge exposed (.inl query)).run before =
      (fun result => (result.1, (result.2, before.2))) <$> (ambient query).run before.1 := by
  simp only [kem, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, simulateQ_spec_query, realizeWord]
  rfl

/-- A current Server leaf of the typed KEM interpreter is the current ambient leaf, lifted to the complete Word state. -/
theorem codex_kem_current (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) :
    (simulateQ (kem setup ambient selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalKemInterface.current query)).run before =
      (fun result => (result.1, (result.2, before.2))) <$> (ambient (.inr query)).run before.1 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.current, simulateQ_spec_query]
  exact codex_kem_ambient setup ambient selected pairs publicKey challenge exposed (.inr query) before

end Codex

/-- Typed callbacks whose root-typed handler is the embedded KEM-typed handler: all except Accept, Finish and the public HMAC. -/
def Embedded : RegistrationNativeRawAdapter.TypedSpec.Domain → Prop
  | .inr (.accept _) => False
  | .inr (.finish _ _) => False
  | .inr (.hmac _ _) => False
  | _ => True

/-- Every embedded callback has a literal certificate. -/
theorem codex_embedded_literal (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (embedded : Embedded query) :
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.LiteralCallback query := by
  rcases query with coin | command
  · trivial
  · cases command <;> first | exact False.elim embedded | trivial

section Typed
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := mlSource) (E := E)) (StateT (Native (n := n) (source := mlSource) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
  (exposed : Bool)
variable (wire : RegistrationNativeWire.Wire)

/-- The Codex typed handler of every literal callback is the Word literal compilation of the root-typed handler. -/
theorem codex_handler_literal (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordTyped.LiteralCallback query) :
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := mlSource) (E := E) setup checks wire query =
      RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire query)
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks wire query allowed) := by
  rcases query with coin | command
  · rfl
  · cases command <;> first | exact False.elim allowed | rfl

/-- For every embedded callback the root-typed handler is the KEM-typed handler embedded in the root-server specification. -/
theorem codex_root_embedded (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (embedded : Embedded query) :
    RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := mlSource) (E := E) setup checks wire query =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler setup checks wire query) := by
  rcases query with coin | command
  · rfl
  · cases command <;> first | exact False.elim embedded | rfl

/-- For every embedded callback the Codex Word family runs the Codex typed handler as the root-coin lift of the typed KEM interpreter on the KEM-typed handler. -/
theorem codex_typed_kem (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (embedded : Embedded query)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire query)).run before =
      rootCoins ((simulateQ (kem setup ambient selected pairs publicKey challenge exposed)
        (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler setup checks wire query)).run before) := by
  rw [codex_handler_literal setup checks wire query (codex_embedded_literal query embedded), codex_family_literal,
    codex_root_embedded setup checks wire query embedded, ← QueryImpl.simulateQ_compose]
  rfl

/-- The public HMAC callback of the Codex typed handler is the root-coin lift of the public HMAC evaluation, with the Word state unchanged. -/
theorem codex_typed_hmac (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire (.inr (.hmac key message)))).run before =
      rootCoins (pure (setup.hmac.eval key message, before)) := by
  rw [codex_handler_literal setup checks wire (.inr (.hmac key message)) trivial, codex_family_literal]
  rfl

end Typed

/-- A mapped typed query under two nested interpreters is the mapped run of the handler's callback. -/
theorem codex_typed_map {S β : Type} {κ : Type} {spec : OracleSpec κ}
    (outer : QueryImpl spec (StateT S (OracleComp RootSpec))) (handler : QueryImpl RegistrationNativeRawAdapter.TypedSpec (OracleComp spec))
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (function : RegistrationNativeRawAdapter.TypedSpec.Range query → β) (before : S) :
    (simulateQ outer (simulateQ handler (function <$> (liftM (RegistrationNativeRawAdapter.TypedSpec.query query) :
      OracleComp RegistrationNativeRawAdapter.TypedSpec _)))).run before =
      (fun result => (function result.1, result.2)) <$> (simulateQ outer (handler query)).run before := by
  rw [simulateQ_map, simulateQ_map, StateT.run_map]
  simp only [simulateQ_spec_query]

/-- One ordinal-indexed low query of the Codex indexed service is the Codex Word family, in the mode of the Accept ordinal, on the actual raw-adapted typed callback. -/
theorem codex_service_low (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (ambient : QueryImpl (Ambient (n := n) (source := mlSource) (E := E)) (StateT (Native (n := n) (source := mlSource) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (selectedAccept ordinal : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey challenge selectedAccept
      (.inl (ordinal, query))).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ambient selected pairs publicKey challenge
        (decide (ordinal = selectedAccept))) (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks query)).run before := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word,
    QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalWordClient.word, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed]

/-- The Build case of the KEM-typed handler: the typed Build reply conversion of the current Build leaf. -/
theorem codex_kemTyped_build (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (session : Nat) (application : Option (Slice U8)) :
    RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler (n := n) (source := mlSource) (E := E) setup checks wire
      (.inr (.build session application)) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply <$>
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.current (.build session application) := rfl

section Concrete
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

local notation "amb" => RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient setup checks wire route representation
  created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

/-- The current Build leaf of the typed KEM interpreter at the concrete Current ambient is the lifted actual Current Build. -/
theorem codex_kem_build (exposed : Bool) (session : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.WordState n mlSource KemSK P) :
    (simulateQ (kem setup amb selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalKemInterface.current (.build session application))).run before =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.sourceBuild setup wire route created credential view
        failure allocation reserveRegistration reservePeer reserveFrame erased helper writer session application).run before := by
  rw [codex_kem_current, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.sourceBuild_ambient setup checks wire route
    representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer session
    application]
  rfl

/-- For every Codex Word state, the Codex low Build of the indexed service with the concrete Current ambient is the root-coin lift of the actual Current Build, with the source's application conversion and the typed and raw reply projections. There is no premise. -/
theorem codex_build (selectedAccept ordinal session : Nat) (payload : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := mlSource) (P := P)
      (KemSK := KemSK)) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks amb selected pairs publicKey challenge
      selectedAccept (.inl (ordinal, .inl (.inr (.build session payload))))).run before =
      rootCoins ((fun result => (RegistrationNativeRawAdapter.responseOption
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result.1), result.2)) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.sourceBuild setup wire route created credential view
          failure allocation reserveRegistration reservePeer reserveFrame erased helper writer session
          (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))).run before) := by
  rw [codex_service_low]
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    simulateQ_spec_query, RegistrationNativeRawAdapter.adapter]
  refine (codex_typed_map _ _ (.inr (.build session (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))))
    RegistrationNativeRawAdapter.responseOption before).trans ?_
  rw [codex_typed_kem setup checks amb selected pairs publicKey challenge _ _ (.inr (.build _ _)) trivial, codex_kemTyped_build,
    simulateQ_map, StateT.run_map, codex_kem_build, ← codex_rootCoins_map, Functor.map_map]

/-- The entry Build restores to the lifted actual Current Build, obtained from the oracle-level `build_real_source` by projecting away the unchanged entry table. -/
private theorem build_restored (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK))
    (before : State n mlSource KemSK P) (session : Nat) (application : Option (Slice U8))
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (prior : WellFormed setup.source setup.hmac memo before) :
    Prod.map id (restore memo.roots history) <$>
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.buildLocal setup wire credential view failure allocation
        erased reservePeer helper writer setup.hmac session application).run before =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.sourceBuild setup wire route created credential view
        failure allocation reserveRegistration reservePeer reserveFrame erased helper writer session application).run
        (restore memo.roots history before) := by
  have lifted := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_real_source setup wire route created
    credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer setup.hmac memo.roots memo history
    before session application state prior rfl
  rw [simulateQ_map, StateT.run_map, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_real,
    Functor.map_map] at lifted
  have projected := congrArg (fun work => Prod.fst <$> work) lifted
  simpa only [Functor.map_map, Function.comp_def, id_map'] using projected

/-- The relational coupling of the entry family with the Codex indexed service holds for every Build query, with no premise beyond the joint relation: both sides are images of the same root-free entry Build run, the Word root history and both caches are unchanged, and the entry invariant is preserved. -/
theorem family_real_build (selectedAccept session : Nat) (payload : Option (Slice U8)) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.FamilyReal (n := n) setup checks representation created selected
      pairs publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased
      helper selectedAccept (.inl (.inr (.build session payload))) := by
  intro ordinal before state codex cache joint
  obtain ⟨memo, history, prior, codexState, tabled, cached⟩ := joint
  simp only at codexState cached
  subst codexState cached
  have left : ∀ exposed : Bool,
      (simulateQ (realImpl setup.source)
        ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family setup checks representation created selected pairs
          publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper
          exposed (.inl (.inr (.build session payload)))).run before)).run state =
        (fun result => ((RegistrationNativeRawAdapter.responseOption
            (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result.1), result.2), state)) <$>
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.buildLocal setup wire credential view failure
            allocation erased reservePeer helper writer setup.hmac session
            (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))).run before := by
    intro exposed
    change (simulateQ (realImpl setup.source) (((fun result => RegistrationNativeRawAdapter.responseOption
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result)) <$>
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build setup wire credential view failure allocation
        erased reservePeer helper writer setup.hmac session
        (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))).run before)).run state = _
    rw [StateT.run_map, simulateQ_map, StateT.run_map,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_real, Functor.map_map]
  rw [left, codex_build, codex_uniform_lift,
    ← build_restored setup created wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased
      helper memo history before session (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)) state prior,
    Functor.map_map, Functor.map_map]
  apply OracleComp.ProgramLogic.Relational.relTriple_map
  apply OracleComp.ProgramLogic.Relational.relTriple_refl_of_mem_support
  intro reached called
  exact ⟨rfl, memo, history, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_wellFormed setup.source setup
    wire credential view failure allocation erased reservePeer helper writer setup.hmac session _ memo before reached prior called,
    rfl, tabled, rfl⟩

end Concrete

#guard_full_output_values codex_build includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.sourceBuild_ambient]
#guard_full_output_values family_real_build includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_real_source,
  codex_build]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.WordSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.WordSpec
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.ActualSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.ActualSpec
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.realizeWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.realizeWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_compile_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_compile_eq
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_lift_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_lift_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_rootCoins_map' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_rootCoins_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_uniform_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_uniform_lift
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.plain
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_family_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_family_realize
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_family_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_family_literal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.kem
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_kem_ambient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_kem_ambient
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_kem_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_kem_current
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.Embedded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.Embedded
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_embedded_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_embedded_literal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_handler_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_handler_literal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_root_embedded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_root_embedded
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_typed_kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_typed_kem
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_typed_hmac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_typed_hmac
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_typed_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_typed_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_service_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_service_low
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_kemTyped_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_kemTyped_build
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_kem_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_kem_build
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.codex_build
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.family_real_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksRealBuild.family_real_build
