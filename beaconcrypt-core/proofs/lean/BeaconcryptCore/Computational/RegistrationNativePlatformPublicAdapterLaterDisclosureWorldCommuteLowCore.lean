-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon
/-! Per-low-query commutation of the route-A' World client with the archival entry service: the objects.

The archival later-disclosure middle hop compares two executions of one first phase. On the Codex side (`codexLow`) every low query is annotated by the archival template (`ArchivalIndexedTemplate.annotated`: the parsed-Accept ordinal and the captured classical fields before and after the callback) and runs the callback-level entry family `LaterDisclosureEntryCallbacks.service` on the entry state, whose 108-byte atom entries are answered by the lazy uniform entry table; a native query is first lowered to low queries exactly as the Codex first program lowers it (`codexNative`, `PublicAdapterLedgerCompile.lower`). On the World-client side (`jointLow`) a native query is answered by the gated native entropy program of the route-A' environment `LaterDisclosureWorldInterpreter.envA` (known kernels) and the shared record World `worldImpl`: environment commands run the environment step, coins, the public hash and the record sends go straight to the World, and the two ordinary sends pass the platform publication gate.

The two state spaces are not functions of each other: the Codex archive grows on every low query, the environment archive only on environment commands. Both are therefore projected to one common view (`viewC`, `viewJ`): the analysis projection `LaterDisclosureWorldCommuteLocal.maskJ` of the Codex state (forgetting only private World accounting and the write-only record journal) and the disclosed archive together with the classical startup fields (`disclose`, a finite set, so repetitions and order are forgotten). The per-query statement is an equation between projected executions, and every query of either side is the projection of one common view-level step `implLow`/`implNative`, defined from the Codex side. The joint invariant `Inv` collects the placement of the environment's World coordinate, the alignment of the Beacon owner table with the World owners, the coverage of the current classical fields by the archive, and the fixed construction record and startup client.

This module defines these objects and proves the generic facts used by the per-query work: the World handler on environment effects, archive linearity of the template annotation, the unfolding of one annotated low query on both sides, the flattening of the World-client environment step, and the query-restricted forms of VCVio's state-projection rule. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (EnvEffects WorldSpec)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal disclose)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA Env EnvM Placed OwnersAligned withWorld worldOf zoom)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World EntryCache maskJ maskE maskW JointA jointA
  jointRunA codexRun)

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

/-! ## The shared record World -/

/-- The guarded record World that the record-view theorems understand (`CborRecordWorldSimulation.guarded`, `C/CborRecordWorldSimulation.lean:47`) at the canonical build of a codec. -/
noncomputable def worldImpl {Reader Response : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (WorldSpec n) (StateT (World n) ProbComp) :=
  CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route

/-- On environment effects the guarded World is the World effect interpreter (no record admission applies). -/
theorem worldImpl_effects {Reader Response : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (query : (EnvEffects n).Domain) :
    worldImpl setup codec route (.inr (.inl query)) = PqxdhRecordLiftWorld.effects query := by
  funext w
  rcases query with coin | request
  · rfl
  · cases request <;> rfl

/-- Environment effects lifted into World queries and answered by the guarded World are answered by the World effect interpreter. -/
theorem worldImpl_lift {Reader Response α : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (EnvEffects n) α) :
    simulateQ (worldImpl setup codec route) (simulateQ PqxdhRecordLiftInterface.effectLift work) =
      simulateQ PqxdhRecordLiftWorld.effects work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.compose, PqxdhRecordLiftInterface.effectLift, simulateQ_spec_query]
  exact worldImpl_effects setup codec route query

/-! ## State-transformer application -/

/-- A state-transformer bind applied to a state. -/
private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m] (work : StateT S m X) (next : X → StateT S m Y)
    (before : S) : (work >>= next) before = work before >>= fun result => next result.1 result.2 := rfl

/-- A state-transformer map applied to a state. -/
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (f : X → Y) (work : StateT S m X)
    (before : S) : (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- A state-transformer `pure` applied to a state. -/
private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl

/-! ## Query-restricted state projection -/

/-- VCVio's invariant-gated state-projection rule (`OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'`) for programs whose queries all satisfy `allowed`; the step and invariant premises are needed only at allowed queries. -/
theorem map_run_allowed {κ σ₁ σ₂ α : Type} {spec : OracleSpec κ}
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp)) (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (allowed : κ → Prop) (inv : σ₁ → Prop) (proj : σ₁ → σ₂)
    (hinv : ∀ t s, allowed t → inv s → ∀ y ∈ support ((impl₁ t).run s), inv y.2)
    (hproj : ∀ t s, allowed t → inv s → Prod.map id proj <$> (impl₁ t).run s = (impl₂ t).run (proj s))
    (oa : OracleComp spec α) (scope : oa.AllQueriesSatisfy allowed) (s : σ₁) (hs : inv s) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s = (simulateQ impl₂ oa).run (proj s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
      rw [allQueriesSatisfy_query_bind_iff] at scope
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
      rw [← hproj t s scope.1 hs, bind_map_left]
      exact bind_congr_of_forall_mem_support _ fun x hx => by
        simpa using ih x.1 (scope.2 x.1) x.2 (hinv t s scope.1 hs x hx)

/-- Invariant preservation through a simulation whose queries all satisfy `allowed`. -/
theorem preserves_allowed {κ σ α : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (StateT σ ProbComp)) (allowed : κ → Prop) (inv : σ → Prop)
    (hinv : ∀ t s, allowed t → inv s → ∀ y ∈ support ((impl t).run s), inv y.2)
    (oa : OracleComp spec α) (scope : oa.AllQueriesSatisfy allowed) (s : σ) (hs : inv s) :
    ∀ y ∈ support ((simulateQ impl oa).run s), inv y.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x =>
      intro y hy
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact hs
  | query_bind t oa ih =>
      rw [allQueriesSatisfy_query_bind_iff] at scope
      intro y hy
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, mem_support_bind_iff] at hy
      obtain ⟨x, hx, hy⟩ := hy
      exact ih x.1 (scope.2 x.1) x.2 (hinv t s scope.1 hs x hx) y hy

/-! ## States, views and the invariant -/

/-- The Codex state of the per-query comparison: the entry state with the lazy entry cache, and the template archive. -/
abbrev CodexState (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) :=
  (State n mlSource KemSK P × EntryCache) × Archive

/-- The common view of both sides: an analysis-projected Codex state and a disclosed archive. -/
abbrev View (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) :=
  (State n mlSource KemSK P × EntryCache) × Reveal

/-- The disclosed classical fields of the startup client, which open every reveal (`LaterDisclosureEnvironment.revealA`). -/
noncomputable def baseOf (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (start : RegistrationNativeKemServerState.State n mlSource) : Reveal :=
  disclose (fields created start)

/-- The classical fields and the Server ephemeral of the zero-root rendering of an entry state: what the template captures after a callback. -/
noncomputable def current (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (e : State n mlSource KemSK P) : Archive :=
  fields created (native zeroRoots e) ++ ephemeral (native zeroRoots e)

/-- The view of a Codex state: the analysis projection of the entry state and cache, and the disclosed archive with the startup fields. -/
noncomputable def viewC (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (start : RegistrationNativeKemServerState.State n mlSource) (c : CodexState n mlSource KemSK P) : View n mlSource KemSK P :=
  (maskJ c.1, disclose c.2 ∪ baseOf created start)

/-- The view of a joint state: the analysis projection of its Codex counterpart (`LaterDisclosureWorldCommuteLocal.jointA`), and the disclosed environment archive with the startup fields. -/
noncomputable def viewJ (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (start : RegistrationNativeKemServerState.State n mlSource) (s : JointA n mlSource KemSK P) : View n mlSource KemSK P :=
  (maskJ (jointA s), disclose s.1.archive ∪ baseOf created start)

/-- The current classical fields of the environment state are already disclosed by its archive and the startup fields. -/
def Covered (a : EA n mlSource KemSK P) : Prop :=
  disclose (current a.created a.entry) ⊆ disclose a.archive ∪ baseOf a.created a.start

/-- The joint invariant: placed World coordinate, Beacon owners aligned with the World owners, current fields covered by the archive, and the fixed construction record and startup client. -/
def Inv (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (start : RegistrationNativeKemServerState.State n mlSource) (s : JointA n mlSource KemSK P) : Prop :=
  Placed s.1 ∧ OwnersAligned s.1.entry s.2 ∧ Covered s.1 ∧ s.1.created = created ∧ s.1.start = start

/-! ## The Codex side -/

section Codex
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

/-- The Codex low query (memo section 7 `codexLow`): the template annotation `ArchivalIndexedTemplate.annotated` (`C/RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.lean:25`) under the callback-level entry service `LaterDisclosureEntryCallbacks.service` (A-FA-12), with the lazy uniform entry table (`LaterDisclosureWorldCommuteLocal.codexRun`), flattened to the Codex state. -/
noncomputable def codexLow : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
    (StateT (CodexState n mlSource KemSK P) ProbComp) := fun query x =>
  (fun r => (r.1.1, (r.2, r.1.2))) <$>
    (codexRun (fun e => (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service setup checks
      representation created selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential
      keyView failure allocation reserveRegistration reservePeer erased helper selectedAccept)
      ((RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := mlSource) created query).run x.2)).run e)).run x.1

/-- The Codex native query: the native query lowered to low queries exactly as the Codex first program lowers it (`PublicAdapterLedgerCompile.lower`, `C/RegistrationNativePlatformPublicAdapterLedgerCompile.lean:18`), then `codexLow`. -/
noncomputable def codexNative : QueryImpl RegistrationNativeInterface.Spec (StateT (CodexState n mlSource KemSK P) ProbComp) :=
  fun query => simulateQ (codexLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView
    failure allocation reserveRegistration reservePeer erased helper selectedAccept)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query)

/-- The common view-level low step, defined from the Codex side: a view is read back as a Codex state (the projected state and the disclosed archive as a list), `codexLow` runs, and its outcome is viewed. -/
noncomputable def implLow (start : RegistrationNativeKemServerState.State n mlSource) :
    QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (StateT (View n mlSource KemSK P) ProbComp) := fun query x =>
  Prod.map id (viewC created start) <$> (codexLow setup checks representation created selected prepared wire route reserveFrame writer
    credential keyView failure allocation reserveRegistration reservePeer erased helper selectedAccept query).run (x.1, x.2.toList)

/-- The common view-level native step: `implLow` on the lowered native query. -/
noncomputable def implNative (start : RegistrationNativeKemServerState.State n mlSource) :
    QueryImpl RegistrationNativeInterface.Spec (StateT (View n mlSource KemSK P) ProbComp) := fun query =>
  simulateQ (implLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure
    allocation reserveRegistration reservePeer erased helper selectedAccept start)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query)

/-- The template Get of the entry service is the zero-root rendering. -/
theorem service_get :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service (n := n) setup checks representation created selected prepared.pairs
      prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation reserveRegistration
      reservePeer erased helper selectedAccept (.inr (.inl ())) =
      fun e => pure (native zeroRoots e, e) := rfl

/-- An indexed low query of the entry service runs the entry family in the mode of its ordinal. -/
theorem service_low (ordinal : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service (n := n) setup checks representation created selected prepared.pairs
      prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation reserveRegistration
      reservePeer erased helper selectedAccept (.inl (ordinal, query)) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n) setup checks representation created selected prepared.pairs
        prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation reserveRegistration
        reservePeer erased helper (decide (ordinal = selectedAccept)) query := rfl

/-- One annotated low query under the entry service: the family in the mode of the parsed-Accept ordinal, followed by the capture of the before fields and the current fields after. -/
theorem annotated_service (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (past : Archive)
    (e : State n mlSource KemSK P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service (n := n) setup checks representation created selected
      prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper selectedAccept)
      ((RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := mlSource) created query).run past)).run e =
      (fun r => ((r.1, past ++ fields created (native zeroRoots e) ++ current created r.2), r.2)) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n) setup checks representation created selected prepared.pairs
          prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation reserveRegistration
          reservePeer erased helper (decide (e.parsedAccepts = selectedAccept)) query).run e := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated, StateT.run, simulateQ_bind,
    simulateQ_spec_query, simulateQ_pure, service_get, service_low]
  simp only [bind_apply, pure_apply, pure_bind, current, map_eq_bind_pure_comp, List.append_assoc]
  rfl

/-- One Codex low query: the entry family in the mode of the parsed-Accept ordinal under the lazy entry table, with the before fields and the current fields after appended to the archive. -/
theorem codexLow_run (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (x : State n mlSource KemSK P × EntryCache)
    (past : Archive) :
    (codexLow setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure allocation
      reserveRegistration reservePeer erased helper selectedAccept query).run (x, past) =
      (fun r => (r.1, (r.2, past ++ fields created (native zeroRoots x.1) ++ current created r.2.1))) <$>
        (codexRun (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family (n := n) setup checks representation created
          selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
          reserveRegistration reservePeer erased helper (decide (x.1.parsedAccepts = selectedAccept)) query)).run x := by
  change (fun r => (r.1.1, (r.2, r.1.2))) <$>
      ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
        ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.service (n := n) setup checks representation created
          selected prepared.pairs prepared.publicKey prepared.challenge wire route reserveFrame writer credential keyView failure allocation
          reserveRegistration reservePeer erased helper selectedAccept)
          ((RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := mlSource) created query).run past)).run
            x.1)).run x.2) = _
  rw [annotated_service]
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codexRun
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  simp only [StateT.run, Functor.map_map]

end Codex

/-! ## The World-client side -/

section Joint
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

/-- The known route-A' environment (`LaterDisclosureWorldInterpreter.envA` with `hidden = false`; the startup is supplied separately, as in `LaterDisclosureWorldInterpreter.envOf`). -/
noncomputable def envKnown : RegistrationNativeEntropyInterface.Environment n (EA n mlSource KemSK P) :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envA setup checks representation writer credential keyView failure
    allocation reserveRegistration reservePeer erased helper false selectedAccept selected prepared (pure none)

/-- The World-client native query (memo section 7 `jointLow`): the gated native entropy dispatch `RegistrationNativePlatformGatedNativeEntropy.native` (`C/RegistrationNativePlatformGatedNativeEntropy.lean:31`) of the known environment with the platform reservation `LaterDisclosureEnvironment.reserveA`, answered by the shared record World `worldImpl` at the ledger codec of the wire, flattened to the joint state. -/
noncomputable def jointLow : QueryImpl RegistrationNativeInterface.Spec (StateT (JointA n mlSource KemSK P) ProbComp) := fun query s =>
  (fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ (worldImpl setup (RegistrationNativeWire.ledgerCodec wire) route)
      ((RegistrationNativePlatformGatedNativeEntropy.native (envKnown setup checks representation writer credential keyView failure allocation
        reserveRegistration reservePeer erased helper selectedAccept selected prepared)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame) query).run s.1)).run s.2

omit primitive in
/-- An entry-state program on the environment state, run against the World, is the flattened entry-state run with the entry put back. -/
theorem jointRunA_zoom {α : Type} (work : StateT (State n mlSource KemSK P) (Env n) α) (a : EA n mlSource KemSK P) (w : World n) :
    (jointRunA (zoom work)).run (a, w) =
      (fun r => (r.1, ({ a with entry := r.2.1 }, r.2.2))) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRun work).run (a.entry, w) := by
  simp only [jointRunA, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRun, zoom, StateT.run, simulateQ_map,
    map_apply, Functor.map_map]

/-- One annotated low query of the known environment: the World-external family in the mode of the parsed-Accept ordinal on the entry coordinate, with the before fields and the current fields after appended to the environment archive. -/
theorem annotatedA_run (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (a : EA n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA setup checks representation writer credential keyView
      failure allocation reserveRegistration reservePeer erased helper false selectedAccept selected prepared query).run a =
      (fun r => (r.1, { a with entry := r.2, archive := (a.archive ++ fields a.created (native zeroRoots a.entry) ++
        current a.created r.2) })) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family setup checks representation a.created selected
          prepared.pairs prepared.publicKey prepared.challenge writer credential keyView failure allocation reserveRegistration reservePeer
          erased helper (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false)
          (decide (a.entry.parsedAccepts = selectedAccept)) query).run a.entry := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.serviceA, StateT.run, bind_apply, pure_apply, map_eq_bind_pure_comp,
    zoom, bind_assoc, current, List.append_assoc]
  rfl

/-- One annotated low query of the known environment run against the World. -/
theorem jointAnnotated_run (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (a : EA n mlSource KemSK P) (w : World n) :
    (jointRunA (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA setup checks representation writer credential
      keyView failure allocation reserveRegistration reservePeer erased helper false selectedAccept selected prepared query)).run (a, w) =
      (fun r => (r.1, ({ a with entry := r.2.1, archive := (a.archive ++ fields a.created (native zeroRoots a.entry) ++
        current a.created r.2.1) }, r.2.2))) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRun
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family setup checks representation a.created selected
            prepared.pairs prepared.publicKey prepared.challenge writer credential keyView failure allocation reserveRegistration reservePeer
            erased helper (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false)
            (decide (a.entry.parsedAccepts = selectedAccept)) query)).run (a.entry, w) := by
  change (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA setup checks representation writer credential keyView
      failure allocation reserveRegistration reservePeer erased helper false selectedAccept selected prepared query).run a)).run w = _
  rw [annotatedA_run]
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRun
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  simp only [StateT.run, Functor.map_map]

/-- A native environment command of the World client is the simulation of its lowered low program by the annotated environment step, run against the World. -/
theorem jointLow_env (command : RegistrationNativeEntropyInterface.EnvQuery) (s : JointA n mlSource KemSK P) :
    (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
      selectedAccept selected prepared wire route reserveFrame (.inr command.val)).run s =
      (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointOfA
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA setup checks representation writer credential
          keyView failure allocation reserveRegistration reservePeer erased helper false selectedAccept selected prepared))
        (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val))).run s := by
  have flat := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.flatten_simulate PqxdhRecordLiftWorld.effects
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA setup checks representation writer credential keyView
      failure allocation reserveRegistration reservePeer erased helper false selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val)) s.1 s.2
  rcases command with ⟨command, environment⟩
  cases command <;>
    first
    | exact False.elim environment
    | (simp only [jointLow, RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativePlatformGatedNativeEntropy.post,
          RegistrationNativeEntropyWorld.native, RegistrationNativeEntropyWorld.environmentStep, envKnown,
          RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envA, StateT.run, bind_apply, pure_apply,
          Prod.mk.eta, bind_pure]
       rw [worldImpl_lift]
       exact flat)

/-- A native coin of the World client is a World coin; the environment state is untouched. -/
theorem jointLow_coin (coin : unifSpec.Domain) (a : EA n mlSource KemSK P) (w : World n) :
    (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
      selectedAccept selected prepared wire route reserveFrame (.inl coin)).run (a, w) =
      (fun r => (r.1, (a, r.2))) <$> (PqxdhRecordLiftWorld.effects (.inl coin)).run w := by
  simp only [jointLow, RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativePlatformGatedNativeEntropy.post,
    RegistrationNativeEntropyWorld.native, PqxdhRecordLiftInterface.coinLift, StateT.run, bind_apply, pure_apply, StateT.lift,
    bind_assoc, pure_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, worldImpl_effects]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

/-- A native public hash of the World client is a World hash request; the environment state is untouched. -/
theorem jointLow_hash (bytes : Pqxdh.Bytes) (a : EA n mlSource KemSK P) (w : World n) :
    (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
      selectedAccept selected prepared wire route reserveFrame (.inr (.hash bytes))).run (a, w) =
      (fun r => (r.1, (a, r.2))) <$> (PqxdhRecordLiftWorld.effects (.inr (.hash bytes))).run w := by
  simp only [jointLow, RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativePlatformGatedNativeEntropy.post,
    RegistrationNativeEntropyWorld.native, PqxdhRecordLiftInterface.effectLift, StateT.run, bind_apply, pure_apply, StateT.lift,
    bind_assoc, pure_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, worldImpl_effects]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

end Joint

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl_effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl_effects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.map_run_allowed' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.map_run_allowed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.preserves_allowed' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.preserves_allowed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.CodexState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.CodexState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.View' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.View

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.baseOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.baseOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.current

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.viewC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.viewC

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.viewJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.viewJ

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.Covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.Covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.Inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.Inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codexLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codexLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codexNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codexNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.implLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.implLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.implNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.implNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.service_get' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.service_get

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.service_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.service_low

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.annotated_service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.annotated_service

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codexLow_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.codexLow_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.envKnown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.envKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointRunA_zoom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointRunA_zoom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.annotatedA_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.annotatedA_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointAnnotated_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointAnnotated_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow_env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow_env

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.jointLow_hash
