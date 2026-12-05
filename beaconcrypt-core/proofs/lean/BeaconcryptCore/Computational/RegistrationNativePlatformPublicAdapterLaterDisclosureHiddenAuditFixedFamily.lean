-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditFixedAccept

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Complete raw dispatch preserves material-equal fixed tables and concrete fallback, using the original controllers and source frame. No private entry seed is observed by the hidden callbacks. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet (Core entryCore entryPut)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P World : Type}

private theorem state_map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  change (work before >>= fun result => pure (f result.1, result.2)) = _
  rw [bind_pure_comp]
  rfl

private theorem fixed_forward {S A : Type}
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : S) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (initial : World) :
    (entryFixedProbHandler world outputs (fun (_ : Unit) => entryPointLift work) ()).run ((before, alloc), initial) =
      (fun result => (result.1.1, ((result.1.2, alloc), result.2))) <$>
        (simulateQ world (work.run before)).run initial := by
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ world ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (entryPointFixed outputs) (simulateQ entryPointEnv (work.run before))).run alloc)).run initial = _
  rw [entry_point_fixed_env]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]

private theorem fixed_invariant_frame (before after : State n mlSource KemSK P)
    (alloc : RegistrationNativeG3FirstTouch.Alloc n) (holds : EntryFixedInvariant before alloc)
    (entries : after.entries = before.entries) (flight : after.inFlight = before.inFlight) :
    EntryFixedInvariant after alloc := by
  unfold EntryFixedInvariant EntryCoverage EntryMemoSupported entryPoints at *
  simpa only [entries, flight] using holds

private theorem core_memo (first second : State n mlSource KemSK P) (related : EntryMemoRelation first second)
    (core : Core n mlSource KemSK P) : EntryMemoRelation (entryPut first core) (entryPut second core) := by
  refine ⟨⟨?_, related.1.2⟩, ?_⟩
  · change entryFrame (entryPut (entryFrame first) core) = entryFrame (entryPut (entryFrame second) core)
    exact congrArg (fun state => entryFrame (entryPut state core)) related.1.1
  · intro reference received atom assigned
    exact related.2 reference received atom assigned

/-- An arbitrary original quiet-core computation sees the SAME shared source frame, preserves the private memo/allocator relation and retains the identical reached World on both sides. -/
theorem entry_fixed_core_relation {A : Type}
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT (Core n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedEntryRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom work)) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom work)) ()).run second)
      (fun left right => left.1 = right.1 ∧ FixedEntryRelated left.2 right.2) := by
  rcases first with ⟨⟨first, firstAlloc⟩, physical⟩
  rcases second with ⟨⟨second, secondAlloc⟩, other⟩
  rcases related with ⟨related, allocated, firstInv, secondInv, firstLive, secondLive, shared⟩
  change firstAlloc = secondAlloc at allocated
  change physical = other at shared
  subst secondAlloc
  subst other
  have cores : entryCore first = entryCore second := by
    change entryCore (entryFrame first) = entryCore (entryFrame second)
    exact congrArg entryCore related.1.1
  rw [fixed_forward world firstTable
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom work) first firstAlloc physical,
    fixed_forward world secondTable
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom work) second firstAlloc physical,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run, cores]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  apply PqxdhServerAuthEntryFactor.relTriple_map_same
  intro result _
  exact ⟨rfl, core_memo first second related result.1.2, rfl,
    fixed_invariant_frame first _ firstAlloc firstInv rfl rfl,
    fixed_invariant_frame second _ firstAlloc secondInv rfl rfl, firstLive, secondLive, rfl⟩

private theorem fixed_map_run {S A B : Type}
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryPointSpec n)) A)
    (f : A → B) (before : (S × RegistrationNativeG3FirstTouch.Alloc n) × World) :
    (entryFixedProbHandler world outputs (fun (_ : Unit) => f <$> work) ()).run before =
      Prod.map f id <$> (entryFixedProbHandler world outputs (fun (_ : Unit) => work) ()).run before := by
  simp only [entryFixedProbHandler, entryFixedHandler, StateT.run, state_map_apply,
    simulateQ_map, Functor.map_map, Prod.map_def, id_eq]

private theorem fixed_map_relation {S A B : Type} {R : ((S × RegistrationNativeG3FirstTouch.Alloc n) × World) →
      ((S × RegistrationNativeG3FirstTouch.Alloc n) × World) → Prop}
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryPointSpec n)) A) (f : A → B)
    (first second : (S × RegistrationNativeG3FirstTouch.Alloc n) × World)
    (held : RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) => work) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) => work) ()).run second)
      (fun left right => left.1 = right.1 ∧ R left.2 right.2)) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) => f <$> work) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) => f <$> work) ()).run second)
      (fun left right => left.1 = right.1 ∧ R left.2 right.2) := by
  rw [fixed_map_run, fixed_map_run]
  apply relTriple_map
  apply relTriple_post_mono held
  intro left right pair
  exact ⟨congrArg f pair.1, pair.2⟩


private theorem point_lift_map {S A B : Type} (f : A → B)
    (work : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A) :
    entryPointLift (f <$> work) = f <$> entryPointLift work := by
  funext before
  simp only [entryPointLift, StateT.run, state_map_apply, simulateQ_map]

private theorem fixed_keep_log_run {A : Type}
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n)) A)
    (before : State n mlSource KemSK P) (log : Log n) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (physical : World) :
    (entryFixedProbHandler world outputs (fun (_ : Unit) => tap work (fun _ _ log => log)) ()).run
        (((before, log), alloc), physical) =
      (fun result : A × ((State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n) × World) =>
        (result.1, (((result.2.1.1, log), result.2.1.2), result.2.2))) <$>
        (entryFixedProbHandler world outputs (fun (_ : Unit) => work) ()).run ((before, alloc), physical) := by
  simp only [entryFixedProbHandler, entryFixedHandler, tap, StateT.run, simulateQ_map,
    state_map_apply, Functor.map_map, Prod.map_def, id_eq]

private theorem fixed_keep_log_relation {A : Type}
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n)) A)
    (first second : GhostFixedState n mlSource KemSK P World) (related : GhostFixedRelated first second)
    (held : RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) => work) ()).run ((first.1.1.1, first.1.2), first.2))
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) => work) ()).run ((second.1.1.1, second.1.2), second.2))
      (fun left right => left.1 = right.1 ∧ FixedEntryRelated left.2 right.2)) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) => tap work (fun _ _ log => log)) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) => tap work (fun _ _ log => log)) ()).run second)
      (fun left right => left.1 = right.1 ∧ GhostFixedRelated left.2 right.2) := by
  rcases first with ⟨⟨⟨first, firstLog⟩, firstAlloc⟩, physical⟩
  rcases second with ⟨⟨⟨second, secondLog⟩, secondAlloc⟩, other⟩
  rw [fixed_keep_log_run, fixed_keep_log_run]
  apply relTriple_map
  apply relTriple_post_mono held
  intro left right pair
  exact ⟨pair.1, pair.2, related.2⟩

private theorem rendered_relation
    (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedEntryRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.rendered roots)) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.rendered roots)) ()).run second)
      (fun left right => left.1 = right.1 ∧ FixedEntryRelated left.2 right.2) := by
  change RelTriple (pure (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native roots first.1.1, first))
    (pure (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native roots second.1.1, second)) _
  exact relTriple_pure_pure ⟨entry_native_eq first.1.1 second.1.1 related.1.1 roots, related⟩

section Family
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
variable {E I : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (world : QueryImpl (EnvEffects n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (materials : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (firstTable slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (secondTable slot)).1)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp)) (exposed : Bool)
local notation "hide" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true
local notation "pointF" => entryPointFamily setup checks representation created selected pairs publicKey challenge writer credential view failure
  allocation reserveRegistration reservePeer erased helper hide exposed
include materials

/-- The complete original hidden raw-family callback retains the strong fixed-table material/fallback relation for EVERY raw query, parser result and original optional outcome. Source invariants are internal. -/
theorem entry_fixed_family_relation
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (first second : FixedEntryState n mlSource KemSK P World) (related : FixedEntryRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable (fun (_ : Unit) => pointF query) ()).run first)
      ((entryFixedProbHandler world secondTable (fun (_ : Unit) => pointF query) ()).run second)
      (fun left right => left.1 = right.1 ∧ FixedEntryRelated left.2 right.2) := by
  rcases query with (coin | command) | overflow
  · exact entry_fixed_core_relation world firstTable secondTable _ first second related
  · cases command
    case accept raw =>
      let acceptWork : StateT (State n mlSource KemSK P) (OracleComp (EntryPointSpec n)) (Option Nat) :=
        match RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
        | none => pure none
        | some packet => RegistrationNativeRawAdapter.resultOption <$>
            entryPointAccept setup.source setup.hmac
              (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation created.seed
                selected pairs publicKey challenge exposed) setup.source.crypto mlSource.verify reserveRegistration packet
      change RelTriple
        ((entryFixedProbHandler world firstTable (fun (_ : Unit) => acceptWork) ()).run first)
        ((entryFixedProbHandler world secondTable (fun (_ : Unit) => acceptWork) ()).run second) _
      dsimp only [acceptWork]
      cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
      | none =>
        exact relTriple_pure_pure ⟨rfl, related⟩
      | some packet =>
        apply fixed_map_relation
        exact entry_fixed_accept_relation world firstTable secondTable materials setup.source setup.hmac
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation created.seed
            selected pairs publicKey challenge exposed)
          setup.source.crypto mlSource.verify reserveRegistration
          (server_old setup checks representation created.seed selected pairs publicKey challenge exposed) packet first second related
    case finish owner raw =>
      change RelTriple
        ((entryFixedProbHandler world firstTable (fun (_ : Unit) => RegistrationNativeRawAdapter.resultOption <$>
          entryPointFinish hide setup.hmac
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed)
            setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
            (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))) ()).run first)
        ((entryFixedProbHandler world secondTable (fun (_ : Unit) => RegistrationNativeRawAdapter.resultOption <$>
          entryPointFinish hide setup.hmac
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed)
            setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
            (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))) ()).run second) _
      apply fixed_map_relation
      have full := entry_fixed_finish_relation world firstTable secondTable materials
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed)
        setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
        (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)) first second related
      rw [entry_fixed_program_nested, entry_fixed_program_nested] at full
      exact full
    case build session payload =>
      let work : StateT (State n mlSource KemSK P)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) (RustM (Option (U64 × alloc.vec.Vec U8))) :=
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build hide setup credential view failure
        allocation erased reservePeer helper writer setup.hmac session
        (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))
      let observe := fun result => RegistrationNativeRawAdapter.responseOption
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result)
      change RelTriple
        ((entryFixedProbHandler world firstTable (fun (_ : Unit) => entryPointLift (observe <$> work)) ()).run first)
        ((entryFixedProbHandler world secondTable (fun (_ : Unit) => entryPointLift (observe <$> work)) ()).run second) _
      simp only [point_lift_map]
      apply fixed_map_relation
      exact entry_fixed_build_relation setup credential view failure allocation erased reservePeer helper writer setup.hmac session
        (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))
        world firstTable secondTable first second related
    all_goals exact entry_fixed_core_relation world firstTable secondTable _ first second related
  · cases overflow <;> exact entry_fixed_core_relation world firstTable secondTable _ first second related

local notation "rawRelated" => entry_fixed_family_relation world firstTable secondTable materials setup checks representation created
  selected pairs publicKey challenge writer credential view failure allocation reserveRegistration reservePeer erased helper

/-- The SAME actual Ghost indexed template preserves its public reply and original log under material-equal fixed tables. Build notes and early Finish notes retain their original cuts, including later failure/refusal. -/
theorem ghost_fixed_template_relation (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (first second : GhostFixedState n mlSource KemSK P World) (related : GhostFixedRelated first second) :
    RelTriple
      ((entryFixedProbHandler world firstTable
        (ghostPointTemplate setup checks representation created selected pairs publicKey challenge writer credential view failure
          allocation reserveRegistration reservePeer erased helper hide selectedAccept) query).run first)
      ((entryFixedProbHandler world secondTable
        (ghostPointTemplate setup checks representation created selected pairs publicKey challenge writer credential view failure
          allocation reserveRegistration reservePeer erased helper hide selectedAccept) query).run second)
      (fun left right => left.1 = right.1 ∧ GhostFixedRelated left.2 right.2) := by
  rcases query with ⟨ordinal, (coin | command) | overflow⟩ | extra
  · exact fixed_keep_log_relation world firstTable secondTable _ first second related (rawRelated _ _ _ _ related.1)
  · cases command
    case build session payload =>
      let work : StateT (State n mlSource KemSK P)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) (RustM (Option (U64 × alloc.vec.Vec U8))) :=
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build hide setup credential view failure allocation
          erased reservePeer helper writer setup.hmac session
          (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))
      let observe := fun result => RegistrationNativeRawAdapter.responseOption
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result)
      change RelTriple
        ((entryFixedProbHandler world firstTable (fun (_ : Unit) => tap (entryPointLift (observe <$> work)) (buildNote session)) ()).run first)
        ((entryFixedProbHandler world secondTable (fun (_ : Unit) => tap (entryPointLift (observe <$> work)) (buildNote session)) ()).run second) _
      simp only [point_lift_map]
      exact ghost_fixed_build_relation world firstTable secondTable setup credential view failure allocation erased reservePeer helper
        writer setup.hmac session (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)) first second related
    case finish owner raw =>
      let actualOld := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon
        (n := n) (mlSource := mlSource) (P := P) setup selected pairs publicKey challenge
        (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
          (.inl (ordinal, .inl (.inr (.finish owner raw)))))
      let actualWire := RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
      let packet := RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)
      change RelTriple
        ((entryFixedProbHandler world firstTable (fun (_ : Unit) => RegistrationNativeRawAdapter.resultOption <$>
          ghostPointFinish hide setup.hmac actualOld setup actualWire owner packet) ()).run first)
        ((entryFixedProbHandler world secondTable (fun (_ : Unit) => RegistrationNativeRawAdapter.resultOption <$>
          ghostPointFinish hide setup.hmac actualOld setup actualWire owner packet) ()).run second) _
      apply fixed_map_relation
      have full := ghost_fixed_finish_relation world firstTable secondTable materials actualOld setup actualWire owner packet
        first second related
      rw [entry_fixed_program_nested, entry_fixed_program_nested] at full
      exact full
    all_goals exact fixed_keep_log_relation world firstTable secondTable _ first second related (rawRelated _ _ _ _ related.1)
  · exact fixed_keep_log_relation world firstTable secondTable _ first second related (rawRelated _ _ _ _ related.1)
  · rcases extra with initial | post
    · cases initial
      change RelTriple
        ((entryFixedProbHandler world firstTable (fun (_ : Unit) => tap
          (entryPointLift (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.rendered
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots)) (fun _ _ log => log)) ()).run first)
        ((entryFixedProbHandler world secondTable (fun (_ : Unit) => tap
          (entryPointLift (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.rendered
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots)) (fun _ _ log => log)) ()).run second) _
      exact fixed_keep_log_relation world firstTable secondTable _ first second related
        (rendered_relation world firstTable secondTable RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots
          _ _ related.1)
    · rcases post with coin | request
      · exact fixed_keep_log_relation world firstTable secondTable _ first second related
          (entry_fixed_core_relation world firstTable secondTable _ _ _ related.1)
      · cases request <;> exact fixed_keep_log_relation world firstTable secondTable _ first second related
          (entry_fixed_core_relation world firstTable secondTable _ _ _ related.1)

omit primitive materials in
private theorem template_controller_run {I A : Type} {spec : OracleSpec I}
    (left right : QueryImpl spec (StateT (GhostFixedState n mlSource KemSK P World) ProbComp))
    (step : ∀ query first second, GhostFixedRelated first second →
      RelTriple ((left query).run first) ((right query).run second)
        (fun a b => a.1 = b.1 ∧ GhostFixedRelated a.2 b.2))
    (work : OracleComp spec A) (first second : GhostFixedState n mlSource KemSK P World)
    (related : GhostFixedRelated first second) :
    RelTriple ((simulateQ left work).run first) ((simulateQ right work).run second)
      (fun a b => a.1 = b.1 ∧ GhostFixedRelated a.2 b.2) := by
  induction work using OracleComp.inductionOn generalizing first second with
  | pure value => exact relTriple_pure_pure ⟨rfl, related⟩
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    apply relTriple_bind (step query first second related)
    intro a b pair
    rcases a with ⟨answer, after⟩
    rcases b with ⟨other, reached⟩
    rcases pair with ⟨same, states⟩
    change answer = other at same
    subst other
    exact ih answer after reached states

/-- Arbitrary adaptive original indexed-template programs preserve the complete actual Ghost log/material relation for fixed material-equal tables. -/
theorem ghost_fixed_template_program {A : Type} (selectedAccept : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)) A)
    (first second : GhostFixedState n mlSource KemSK P World) (related : GhostFixedRelated first second) :
    RelTriple
      ((simulateQ (entryFixedProbHandler world firstTable
        (ghostPointTemplate setup checks representation created selected pairs publicKey challenge writer credential view failure
          allocation reserveRegistration reservePeer erased helper hide selectedAccept)) work).run first)
      ((simulateQ (entryFixedProbHandler world secondTable
        (ghostPointTemplate setup checks representation created selected pairs publicKey challenge writer credential view failure
          allocation reserveRegistration reservePeer erased helper hide selectedAccept)) work).run second)
      (fun left right => left.1 = right.1 ∧ GhostFixedRelated left.2 right.2) :=
  template_controller_run _ _
    (ghost_fixed_template_relation world firstTable secondTable materials setup checks representation created selected pairs publicKey
      challenge writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept)
    work first second related

end Family
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_core_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_core_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_core_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_family_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_family_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_family_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_fixed_accept_relation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_template_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_template_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_template_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_finish_relation]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_template_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_template_program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_template_program includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_template_relation]
