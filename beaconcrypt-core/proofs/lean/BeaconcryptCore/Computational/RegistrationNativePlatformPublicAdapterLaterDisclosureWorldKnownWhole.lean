-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldRevealFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEvents
import BeaconcryptCore.Computational.RegistrationNativeSelectedRecordTrace
/-! Whole-program commute of the known World client with the root-free entry client.

For every reached World startup, the known World client (startup, KEM preparation through `coinLift`, the post-extended gated program `LaterDisclosureGatedProgram.program` under the shared guarded record World `worldImpl`) and the ideal entry game of the entry client (`RootDerivationHybrid.uniform` of `LaterDisclosureEntryFactor.entryClient`, the indexed template program under the callback-level entry service with the lazy entry table) give the same distribution of every final decision that reads the first-phase value, the post output and the ledger. The World-side decision is `RegistrationNativeSelectedRecordTrace.outcomeSelected`, which is exactly how the record observer reads the record view (`RegistrationNativeLorRecordSecurity.record_event`); the entry-side decision is the `LaterDisclosureEvents.lift` decision of `ArchivalIndexedGame.after`.

The proof composes the first-phase common-view equality `first_views`/`first_inv` with a post-phase commute:
- the gated World program is the joint first phase `jointLow` followed by the World post step (`world_split`); the gated native entropy program always reaches an outcome, so the empty-outcome branch of `postStep` is never taken;
- the indexed template program is the Codex first phase `codexNative` (the template annotation of the lowered first program, `codex_flat`), the terminal Get, which reads the zero-root rendering and leaves the state unchanged, and the template post (`codex_split`);
- the World post (`postWorld`: coins and hashes as World effects, HMAC public) and the entry post (`EntryCallbacks.post` quiet callbacks under the lazy table) have the same output distribution from every World and every entry state with that World put back (`post_commute`, through the World-interpreter post and the accepted per-query step `WorldNeutralBeacon.post_query_step`);
- the Codex reveal (startup fields, archive, terminal fields) and the World reveal `revealA` are both the reveal coordinate of the common view joined with the terminal fields, and the terminal fields are covered on the World side by the joint invariant (`codex_post_view`, `world_post_view`).

`whole_prepared` is the result for one supported startup, one prepared KEM draw and one World with the analysis view of the startup World. `known_start` adds the KEM draw at the configuration's parameters, and `known_run` adds the startup: it rewrites the startup-averaged entry game directly into the distribution of the decision on the known World run. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open PqxdhRecordLiftInterface (WorldSpec coinLift)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal disclose)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow (worldImpl worldImpl_effects jointLow codexLow codexNative
  viewC viewJ Inv baseOf fields_current)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (JointA World EntryCache maskJ maskE maskW joint jointA
  codexRun jointRun)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment (startA revealA continuationA reserveA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary (coldOf)
open RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram (postWorld postStep)
open RegistrationWorldCoinCompiler (eraseCoin)

/-! ## Post phase -/

section Post
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E I β Value Out : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- One World-interpreter post query, run against the World, is the World post query with the entry state untouched. -/
private theorem post_world_query {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain) (s : State n mlSource KemSK P × World n) :
    Prod.map id Prod.snd <$> (jointRun (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.post (n := n)
      (mlSource := mlSource) setup checks representation created selected pairs publicKey challenge writer query)).run s =
      (simulateQ (worldImpl setup codec route) (postWorld setup.hmac query)).run s.2 := by
  obtain ⟨e, w⟩ := s
  rcases query with coin | (⟨key, message⟩ | bytes)
  · have run : (jointRun (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.post (n := n)
        (mlSource := mlSource) setup checks representation created selected pairs publicKey challenge writer (.inl coin))).run (e, w) =
        (fun r => (r.1, (e, r.2))) <$> (PqxdhRecordLiftWorld.effects (.inl coin)).run w :=
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointRun_world (.inl coin) e w
    rw [run, Functor.map_map]
    simp only [postWorld, PqxdhRecordLiftInterface.effectLift, simulateQ_spec_query, worldImpl_effects]
    exact id_map _
  · rfl
  · have run : (jointRun (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.post (n := n)
        (mlSource := mlSource) setup checks representation created selected pairs publicKey challenge writer (.inr (.hash bytes)))).run (e, w) =
        (fun r => (r.1, (e, r.2))) <$> (PqxdhRecordLiftWorld.effects (.inr (.hash bytes))).run w :=
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointRun_world (.inr (.hash bytes)) e w
    rw [run, Functor.map_map]
    simp only [postWorld, PqxdhRecordLiftInterface.effectLift, simulateQ_spec_query, worldImpl_effects]
    exact id_map _

/-- The World post of an arbitrary adaptive post continuation has the output distribution of the World-interpreter post run against the World, from any entry state. -/
theorem post_world {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec β) (e : State n mlSource KemSK P) (w : World n) :
    Prod.fst <$> (simulateQ (worldImpl setup codec route) (simulateQ (postWorld setup.hmac) work)).run w =
      Prod.fst <$> (jointRun (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.post (n := n)
        (mlSource := mlSource) setup checks representation created selected pairs publicKey challenge writer) work)).run (e, w) := by
  have projected := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointOf
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.post (n := n) (mlSource := mlSource) setup checks
        representation created selected pairs publicKey challenge writer))
    (worldImpl setup codec route ∘ₛ postWorld setup.hmac) Prod.snd
    (fun query s => post_world_query setup checks representation created selected pairs publicKey challenge route writer codec query s)
    work (e, w)
  rw [← QueryImpl.simulateQ_compose, ← projected, Functor.map_map,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRun_simulate]
  rfl

/-- The entry post of an arbitrary adaptive post continuation reads its entry state only through the analysis projection. -/
theorem post_input (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec β)
    (x : State n mlSource KemSK P × EntryCache) :
    Prod.fst <$> (codexRun (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.post setup checks
      representation created selected pairs publicKey challenge wire route reserveFrame writer) work)).run (maskJ x) =
      Prod.fst <$> (codexRun (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.post setup checks
        representation created selected pairs publicKey challenge wire route reserveFrame writer) work)).run x := by
  have input := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_input _
    (fun query => (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.post_query_step (n := n) (mlSource := mlSource)
      setup checks representation
        created selected pairs publicKey challenge wire route reserveFrame writer query).input) work x
  have projected := congrArg (fun computation => Prod.fst <$> computation) input
  simp only [Functor.map_map] at projected
  exact projected

/-- Post commute: from every World, the World post (`postWorld`: coins and hashes as World effects, HMAC public, under the guarded World) and the entry post (`EntryCallbacks.post` quiet callbacks under the lazy entry table) of an arbitrary adaptive post continuation have the same output distribution, where the entry post starts from the analysis view of any entry state with that World put back. -/
theorem post_commute {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec β) (e : State n mlSource KemSK P) (w : World n) :
    Prod.fst <$> (simulateQ (worldImpl setup codec route) (simulateQ (postWorld setup.hmac) work)).run w =
      Prod.fst <$> (codexRun (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.post setup checks
        representation created selected pairs publicKey challenge wire route reserveFrame writer) work)).run (maskJ (joint (e, w))) := by
  have step := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_step (n := n) (mlSource := mlSource) _ _
    (fun query => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.post_query_step (n := n) (mlSource := mlSource)
      setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer query) work
  have commuted := congrArg (fun computation => Prod.fst <$> computation) (step.commutes (e, w))
  simp only [Functor.map_map] at commuted
  rw [post_world setup checks representation created selected pairs publicKey challenge route writer codec work e w,
    post_input setup checks representation created selected pairs publicKey challenge wire route reserveFrame writer work]
  exact commuted

/-- The common post client on the common view: the first-phase value and ledger, and a view whose reveal coordinate is joined with the terminal classical fields of its state; the entry post runs from the viewed state and the decision reads the value, the post output and the ledger. -/
noncomputable def postView (second : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (event : (Value × Out) × RegistrationNativeLedger.State → Bool)
    (z : (Value × RegistrationNativeLedger.State) × RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.View n mlSource KemSK P) :
    ProbComp Bool :=
  (fun output => event ((z.1.1, output), z.1.2)) <$>
    (Prod.fst <$> (codexRun (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.post setup checks
      representation created selected pairs publicKey challenge wire route reserveFrame writer)
      (second (.ok z.1.1) (z.2.2 ∪ disclose (fields created (native zeroRoots z.2.1.1)))))).run z.2.1)

/-- An entry post continuation followed by a pure decision, under the lazy entry table, is the decision of the flattened entry post. -/
theorem post_decision {γ : Type} (decide : β → γ) (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec β)
    (e : State n mlSource KemSK P) (cache : EntryCache) :
    Prod.fst <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl (Prod.fst <$> (simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.post setup checks representation created selected pairs
        publicKey challenge wire route reserveFrame writer) (work >>= fun output => pure (decide output))).run e)).run cache =
      decide <$> (Prod.fst <$> (codexRun (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.post setup checks
        representation created selected pairs publicKey challenge wire route reserveFrame writer) work)).run (e, cache)) := by
  change _ = decide <$> (Prod.fst <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl ((simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.post setup checks representation created selected pairs
        publicKey challenge wire route reserveFrame writer) work).run e)).run cache))
  simp only [bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map]

end Post

/-! ## The Codex side -/

section Codex
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E I α β : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
variable [primitive : AdapterSealPrimitive.Operations]
variable (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp)) (selectedAccept : Nat)

private theorem codexLow_raw (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (e : State n mlSource KemSK P)
    (cache : EntryCache) (past : Archive) :
    (codexLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper selectedAccept query).run ((e, cache), past) =
      (fun r => (r.1.1.1, ((r.1.2, r.2), r.1.1.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
        ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service (n := n) setup checks representation
          created selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure
          allocation reserveRegistration reservePeer erased helper selectedAccept)
          ((RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := mlSource) created query).run
            past)).run e)).run cache := by
  change (fun r => (r.1.1, (r.2, r.1.2))) <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
    ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service (n := n) setup checks representation
      created selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure
      allocation reserveRegistration reservePeer erased helper selectedAccept)
      ((RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := mlSource) created query).run
        past)).run e)).run cache) = _
  rw [Functor.map_map]

/-- The Codex low simulation of a low program is the template annotation of that program under the entry service and the lazy entry table, flattened. -/
theorem codex_flat (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec α) (e : State n mlSource KemSK P)
    (cache : EntryCache) (past : Archive) :
    (simulateQ (codexLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure
      allocation reserveRegistration reservePeer erased helper selectedAccept) work).run ((e, cache), past) =
      (fun r => (r.1.1.1, ((r.1.2, r.2), r.1.1.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
        ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service (n := n) setup checks representation
          created selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure
          allocation reserveRegistration reservePeer erased helper selectedAccept)
          ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := mlSource) created) work).run
            past)).run e)).run cache := by
  induction work using OracleComp.inductionOn generalizing e cache past with
  | pure value => simp
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
      rw [codexLow_raw, bind_map_left]
      exact bind_congr fun r => ih _ _ _ _

/-- Template post queries under the entry service are the entry post callbacks. -/
theorem service_post (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec β) :
    simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service (n := n) setup checks representation created
      selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper selectedAccept)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.post (n := n) (source := mlSource)) work) =
      simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.post setup checks representation created selected
        prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  exact simulateQ_spec_query _ _

/-- The indexed template program under the entry service and the lazy entry table: the Codex first phase of the native program, then the terminal Get (the zero-root rendering of the reached entry state, which stays unchanged) and the post continuation on the normalized reveal (startup fields, captured archive, terminal fields). -/
theorem codex_split (program : OracleComp RegistrationNativeInterface.Spec α)
    (start : RegistrationNativeKemServerState.State n mlSource)
    (after : RustM α → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (e : State n mlSource KemSK P) (cache : EntryCache) :
    (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl (Prod.fst <$> (simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service (n := n) setup checks representation created
        selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
        reserveRegistration reservePeer erased helper selectedAccept)
      (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created start []
        (simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower program) after)).run e)).run' cache =
      (simulateQ (codexNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView
        failure allocation reserveRegistration reservePeer erased helper selectedAccept) program).run ((e, cache), []) >>= fun y =>
        Prod.fst <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl (Prod.fst <$> (simulateQ
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service (n := n) setup checks representation created
            selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
            reserveRegistration reservePeer erased helper selectedAccept)
          (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.post (n := n) (source := mlSource))
            (after (.ok y.1) (disclose (fields created start ++ y.2.2 ++ fields created (native zeroRoots y.2.1.1)))))).run
          y.2.1.1)).run y.2.1.2 := by
  rw [StateT.run'_eq,
    show simulateQ (codexNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView
      failure allocation reserveRegistration reservePeer erased helper selectedAccept) program =
      simulateQ (codexLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure
        allocation reserveRegistration reservePeer erased helper selectedAccept)
        (simulateQ RegistrationNativePlatformPublicAdapterLedgerCompile.lower program) from
      QueryImpl.simulateQ_compose _ _ program,
    codex_flat, bind_map_left]
  unfold RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program
  rw [simulateQ_bind, StateT.run_bind, map_bind, simulateQ_bind, StateT.run_bind, map_bind]
  refine bind_congr fun p => ?_
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rfl

end Codex

/-! ## The World side -/

section Joint
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E I α Value Out Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- The gated native environment step of the known environment, run against the guarded World, is the joint low simulation, unflattened. -/
theorem joint_flat (program : OracleComp RegistrationNativeInterface.Spec α) (a : EA n mlSource KemSK P) (w : World n) :
    (simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route)
      ((simulateQ (RegistrationNativePlatformGatedNativeEntropy.native
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.envKnown setup checks representation writer credential keyView
          failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared)
        (reserveA reserveFrame)) program).run a)).run w =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> (simulateQ (jointLow setup checks representation writer credential keyView failure allocation
        reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame) program).run (a, w) := by
  have flat := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.flatten_simulate
    (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route)
    (RegistrationNativePlatformGatedNativeEntropy.native
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.envKnown setup checks representation writer credential keyView
        failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared)
      (reserveA reserveFrame)) program a w
  refine Eq.trans ?_ (congrArg (fun computation => (fun r => ((r.1, r.2.1), r.2.2)) <$> computation) flat)
  rw [Functor.map_map]
  exact (id_map _).symm

/-- The post-extended gated World program of the known environment, observed through a decision on the first-phase value, the post output and the ledger: the joint first phase, then the World post on the first-phase value and the reveal of the reached environment state. The gated native entropy program always reaches an outcome, so the empty-outcome branch of the post step does not occur. -/
theorem world_split (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (a : EA n mlSource KemSK P)
    (second : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (event : (Value × Out) × RegistrationNativeLedger.State → Bool) (w : World n) :
    (fun r => RegistrationNativeSelectedRecordTrace.outcomeSelected event r.1) <$>
      (simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.envKnown setup checks representation writer credential
            keyView failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared)
          (reserveA reserveFrame) crypto codec serverKid bounds work created a setup.hmac (continuationA second))).run w =
      (simulateQ (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased
        helper selectedAccept selected prepared wire route reserveFrame)
        (RegistrationNativeLedger.wrap crypto codec serverKid bounds
          (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P work))).run (a, w) >>= fun x =>
        (fun r => event ((x.1.1, r.1), x.1.2)) <$> (simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route)
          (simulateQ (postWorld setup.hmac) (second (.ok x.1.1) (revealA x.2.1)))).run x.2.2 := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program_bind]
  -- `GatedNativeEntropy.program` maps every first-phase result to `some`; only the outcome branch of `postStep` is reached.
  unfold RegistrationNativePlatformGatedNativeEntropy.program
  rw [simulateQ_bind, StateT.run_bind, simulateQ_map, StateT.run_map, bind_map_left, joint_flat, bind_map_left, map_bind]
  refine bind_congr fun x => ?_
  rcases x with ⟨⟨value, ledger⟩, state, world⟩
  simp only [postStep, simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

end Joint

/-! ## The whole program at a prepared KEM draw -/

section Whole
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E I Value Out Reader Response : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK mlSource)
    (supported : some initial ∈ support (RegistrationNativeExperiment.start setup mlSource ensureInit identityIndex serverKeyId))
    (previous : P) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (world : World n)
    (ledger : maskW world = maskW initial.state.server.world.world.1)
    (second : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (event : (Value × Out) × RegistrationNativeLedger.State → Bool)

/-- On the Codex side the post client after the terminal Get is the common post client on the common view of the reached Codex state. -/
theorem codex_post_view (y : (Value × RegistrationNativeLedger.State) ×
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.CodexState n mlSource KemSK P) :
    Prod.fst <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl (Prod.fst <$> (simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service (n := n) setup checks representation initial.created
        selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer initial.credential keyView failure
        allocation reserveRegistration reservePeer erased helper selectedAccept)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.post (n := n) (source := mlSource))
        (second (Prod.fst <$> (RustM.ok y.1 : RustM (Value × RegistrationNativeLedger.State)))
          (disclose (fields initial.created (RegistrationNativeKemServerState.project initial.state) ++ y.2.2 ++
            fields initial.created (native zeroRoots y.2.1.1))) >>= fun output =>
          pure (RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift event initial.public (.ok y.1) output)))).run
      y.2.1.1)).run y.2.1.2 =
      postView setup checks representation initial.created selected prepared.pairs prepared.publicKey prepared.challenge wire route
        reserveFrame writer second event (y.1, viewC initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) y.2) := by
  rw [service_post, post_decision]
  have reveal : disclose (fields initial.created (RegistrationNativeKemServerState.project initial.state) ++ y.2.2 ++
      fields initial.created (native zeroRoots y.2.1.1)) =
      (disclose y.2.2 ∪ baseOf initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state)) ∪
        disclose (fields initial.created (native zeroRoots (maskE y.2.1.1))) := by
    rw [RegistrationNativePlatformPublicAdapterArchivalCapture.disclose_append,
      RegistrationNativePlatformPublicAdapterArchivalCapture.disclose_append,
      Finset.union_comm (disclose (fields initial.created (RegistrationNativeKemServerState.project initial.state))) (disclose y.2.2)]
    rfl
  rw [reveal]
  exact congrArg (fun computation => (fun output => event ((y.1.1, output), y.1.2)) <$> computation)
    (post_input setup checks representation initial.created selected prepared.pairs prepared.publicKey prepared.challenge wire route
      reserveFrame writer _ y.2.1).symm

omit primitive in
/-- On the World side, on every state satisfying the joint invariant, the World post client is the common post client on the common view of the reached joint state. -/
theorem world_post_view (x : (Value × RegistrationNativeLedger.State) × JointA n mlSource KemSK P)
    (invariant : Inv initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) x.2) :
    (fun r => event ((x.1.1, r.1), x.1.2)) <$> (simulateQ (worldImpl setup codec route)
        (simulateQ (postWorld setup.hmac) (second (.ok x.1.1) (revealA x.2.1)))).run x.2.2 =
      postView setup checks representation initial.created selected prepared.pairs prepared.publicKey prepared.challenge wire route
        reserveFrame writer second event (x.1, viewJ initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) x.2) := by
  have covered : disclose (fields initial.created (native zeroRoots x.2.1.entry)) ⊆
      (viewJ initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) x.2).2 := by
    have cover := invariant.2.2.1
    unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.Covered at cover
    rw [invariant.2.2.2.1, invariant.2.2.2.2] at cover
    exact (fields_current initial.created x.2.1.entry).trans cover
  have joined : (viewJ initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) x.2).2 ∪
      disclose (fields initial.created (native zeroRoots
        (viewJ initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) x.2).1.1)) =
      (viewJ initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) x.2).2 :=
    Finset.union_eq_left.mpr covered
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.reveal_view _ _ x.2 invariant]
  have posted := post_commute setup checks representation initial.created selected prepared.pairs prepared.publicKey prepared.challenge
    wire route reserveFrame writer codec
    (second (.ok x.1.1) (viewJ initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) x.2).2)
    x.2.1.entry x.2.2
  dsimp only [postView]
  rw [joined]
  refine Eq.trans (Functor.map_map Prod.fst (fun output => event ((x.1.1, output), x.1.2)) _).symm ?_
  exact congrArg _ posted

include supported ledger in
/-- The whole program at one supported startup, one prepared KEM draw and one World with the analysis view of the startup World: the indexed template program (annotated compiled first phase, terminal Get, post) under the entry service and the lazy entry table, observed through the `LaterDisclosureEvents.lift` decision, and the post-extended gated World program of the known environment under the guarded World, observed through `outcomeSelected` of the same event, have the same distribution. -/
theorem whole_prepared :
    (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl (Prod.fst <$> (simulateQ
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service (n := n) setup checks representation initial.created
        selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer initial.credential keyView failure
        allocation reserveRegistration reservePeer erased helper selectedAccept)
      (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program initial.created
        (RegistrationNativeKemServerState.project initial.state) []
        (RegistrationNativePlatformPublicAdapterLedgerCompile.program setup.source.crypto codec initial.public.serverKeyId bounds
          PqxdhDeploymentInterface.Mode.P work)
        (fun result reveal => do
          let output ← second (Prod.fst <$> result) reveal
          pure (RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift event initial.public result output)))).run
      (coldOf (RegistrationNativeKemServerState.project initial.state) previous))).run' ∅ =
      (fun r => RegistrationNativeSelectedRecordTrace.outcomeSelected event r.1) <$>
        (simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.envKnown setup checks representation writer
              initial.credential keyView failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared)
            (reserveA reserveFrame) setup.source.crypto codec initial.public.serverKeyId bounds
            (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P work) initial.created
            (startA previous (eraseInitial initial)) setup.hmac (continuationA second))).run world := by
  refine (codex_split ..).trans (Eq.trans ?_ (world_split ..).symm)
  refine (bind_congr fun y => codex_post_view (y := y) ..).trans ?_
  refine Eq.trans ?_ (bind_congr_of_forall_mem_support _ fun x reached =>
    (world_post_view setup checks representation writer selected prepared wire route reserveFrame initial
      (RegistrationNativeWire.ledgerCodec wire) second event x
      (first_inv setup checks representation writer keyView failure allocation reserveRegistration reservePeer erased helper
        selectedAccept selected prepared wire route reserveFrame bounds work ensureInit identityIndex serverKeyId initial supported
        previous codec world ledger x reached)).symm)
  exact (bind_map_left (Prod.map id (viewC initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state))) _
      (postView setup checks representation initial.created selected prepared.pairs prepared.publicKey prepared.challenge wire route
        reserveFrame writer second event)).symm.trans
    ((congrArg (· >>= postView setup checks representation initial.created selected prepared.pairs prepared.publicKey
        prepared.challenge wire route reserveFrame writer second event)
      (first_views setup checks representation writer keyView failure allocation reserveRegistration reservePeer erased helper
        selectedAccept selected prepared wire route reserveFrame bounds work ensureInit identityIndex serverKeyId initial supported
        previous codec world ledger).symm).trans (bind_map_left _ _ _))

include supported ledger in
/-- First-phase support transport: every reached World-side first-phase outcome has a reached Codex first-phase outcome with the same first-phase value and ledger and the same common view, and the World reveal `revealA` of the reached environment state is the reveal coordinate of that Codex view. -/
theorem first_support :
    ∀ x ∈ support ((simulateQ (jointLow setup checks representation writer initial.credential keyView failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame)
      (RegistrationNativeLedger.wrap setup.source.crypto codec initial.public.serverKeyId bounds
        (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P
          (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P work)))).run
      (startA previous (eraseInitial initial), world)),
    ∃ y ∈ support ((simulateQ (codexNative setup checks representation initial.created selected prepared wire route reserveFrame
      writer initial.credential keyView failure allocation reserveRegistration reservePeer erased helper selectedAccept)
      (RegistrationNativeLedger.wrap setup.source.crypto codec initial.public.serverKeyId bounds
        (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P
          (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P work)))).run
      ((coldOf (RegistrationNativeKemServerState.project initial.state) previous, ∅), [])),
      y.1 = x.1 ∧
        viewC initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) y.2 =
          viewJ initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) x.2 ∧
        revealA x.2.1 = (viewC initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) y.2).2 := by
  intro x reached
  have images := congrArg (fun computation => support computation)
    (first_views setup checks representation writer keyView failure allocation reserveRegistration reservePeer erased helper
      selectedAccept selected prepared wire route reserveFrame bounds work ensureInit identityIndex serverKeyId initial supported
      previous codec world ledger)
  simp only [support_map] at images
  have mem := Set.mem_image_of_mem
    (Prod.map id (viewJ initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state))) reached
  rw [images] at mem
  obtain ⟨y, found, same⟩ := mem
  refine ⟨y, found, congrArg Prod.fst same, congrArg Prod.snd same, ?_⟩
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.reveal_view _ _ x.2
    (first_inv setup checks representation writer keyView failure allocation reserveRegistration reservePeer erased helper
      selectedAccept selected prepared wire route reserveFrame bounds work ensureInit identityIndex serverKeyId initial supported
      previous codec world ledger x reached)]
  exact (congrArg (fun view => view.2.2) same).symm

end Whole

/-! ## The configured clients -/

section Configured
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable {Value Out : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
variable (event : (Value × Out) × RegistrationNativeLedger.State → Bool)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Per reached World startup: the ideal entry game of the entry client at the restored native startup record equals the decision on the remaining known World run (KEM preparation through `coinLift`, then the post-extended gated program) from the reached World. -/
theorem known_start (target : Fin budget.accept × Fin budget.capacity)
    (reached : Option (RegistrationNativeExperiment.Initial n KemSK source) × World n)
    (supported : reached ∈ support ((simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
      RegistrationNativePlatformPublicAdapterRouting.route)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW setup source ensureInit identityIndex
        serverKeyId)).run PqxdhRecordLiftWorld.initial))
    (initial : RegistrationNativeExperiment.Initial n KemSK source) (found : reached.1 = some initial) :
    RegistrationNativePlatformPublicAdapterRootDerivationHybrid.uniform
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient configuration bounds PqxdhDeploymentInterface.Mode.P
          first (RegistrationNativePlatformPublicAdapterArchivalIndexedGame.after second
            (RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift event)) budget previous
          (restoreInitial initial (eraseCoin reached.2)) target.1 target.2) =
      (fun r => RegistrationNativeSelectedRecordTrace.outcomeSelected event r.1) <$>
        (simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
          RegistrationNativePlatformPublicAdapterRouting.route) (do
          let prepared ← simulateQ coinLift
            (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
          RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envOf configuration false initial target.1.val
              target.2.val prepared)
            (reserveA configuration.reserveFrame) setup.source.crypto
            (RegistrationNativeWire.ledgerCodec
              (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
            initial.public.serverKeyId bounds
            (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public))
            initial.created (startA previous initial) setup.hmac (continuationA (second initial.public)))).run reached.2 := by
  obtain ⟨native, restored, masked⟩ := start_native setup (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
    RegistrationNativePlatformPublicAdapterRouting.route ensureInit identityIndex serverKeyId reached supported initial found
  rw [uniform_entryClient, simulateQ_bind, StateT.run_bind, map_bind]
  conv_lhs => rw [← prepare_marginal setup (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
    RegistrationNativePlatformPublicAdapterRouting.route
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2) reached.2]
  rw [bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun x drawn => ?_
  have key := whole_prepared setup checks configuration.agreement.representation
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin) configuration.reserveRegistration
    configuration.reservePeer configuration.erased (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    target.1.val target.2.val x.1 RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
    configuration.reserveFrame bounds (first (restoreInitial initial (eraseCoin reached.2)).public) ensureInit identityIndex serverKeyId
    (restoreInitial initial (eraseCoin reached.2)) native previous
    (RegistrationNativeWire.ledgerCodec
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)) x.2
    ((prepare_ledger setup _ _ _ reached.2 x drawn).trans masked) (second (restoreInitial initial (eraseCoin reached.2)).public) event
  rw [restored] at key
  exact key

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Whole-run commute: the startup-averaged ideal entry game of the entry client, observed through the `LaterDisclosureEvents.lift` decision of `event`, equals the distribution of `outcomeSelected event` on the known World run under the guarded World at the ledger codec of the concrete wire and the platform routing. A failed startup gives `false` on the left and the empty outcome on the right. -/
theorem known_run (target : Fin budget.accept × Fin budget.capacity) :
    (do
      let sampled ← RegistrationNativeExperiment.start (n := n) setup source ensureInit identityIndex serverKeyId
      match sampled with
      | none => pure false
      | some initial =>
        RegistrationNativePlatformPublicAdapterRootDerivationHybrid.uniform
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient configuration bounds
            PqxdhDeploymentInterface.Mode.P first (RegistrationNativePlatformPublicAdapterArchivalIndexedGame.after second
              (RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift event)) budget previous initial target.1 target.2)) =
      (fun r => RegistrationNativeSelectedRecordTrace.outcomeSelected event r.1) <$>
        (simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
          RegistrationNativePlatformPublicAdapterRouting.route)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.knownWork (n := n) (KemSK := KemSK) configuration bounds
            first second budget previous ensureInit identityIndex serverKeyId target)).run PqxdhRecordLiftWorld.initial := by
  refine (start_known setup (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
    RegistrationNativePlatformPublicAdapterRouting.route ensureInit identityIndex serverKeyId (fun initial =>
      RegistrationNativePlatformPublicAdapterRootDerivationHybrid.uniform
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient configuration bounds
          PqxdhDeploymentInterface.Mode.P first (RegistrationNativePlatformPublicAdapterArchivalIndexedGame.after second
            (RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift event)) budget previous initial target.1 target.2))).trans ?_
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.knownWork_unfold,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith_unfold, simulateQ_bind, StateT.run_bind, map_bind]
  refine bind_congr_of_forall_mem_support _ fun reached supported => ?_
  obtain ⟨started, world⟩ := reached
  cases started with
  | none =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    rfl
  | some initial =>
    exact known_start configuration bounds first second budget previous ensureInit identityIndex serverKeyId event target
      (some initial, world) supported initial rfl

end Configured

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.post_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.post_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.post_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.post_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.post_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.post_commute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.postView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.postView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.post_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.post_decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.codex_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.codex_flat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.service_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.service_post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.codex_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.codex_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.joint_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.joint_flat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.codex_post_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.codex_post_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_post_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_post_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.whole_prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.whole_prepared

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.first_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.first_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.known_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.known_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.known_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.known_run
