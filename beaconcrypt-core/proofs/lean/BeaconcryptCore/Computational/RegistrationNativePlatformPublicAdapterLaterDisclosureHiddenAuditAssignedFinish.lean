-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditAssignedKernel

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Actual Finish kernel materialization uses the received reference of the completed original driver. Prefix, failed completion and full concrete overflow retain their original code and effects. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State lookup)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

private theorem coins_support {A : Type} (work : ProbComp A) :
    support (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins (n := n) work) = support work := by
  change support (OracleComp.liftComp work (EnvEffects n)) = support work
  exact OracleComp.support_liftComp work

private theorem full_simulation_support {I J A : Type} {spec : OracleSpec I} {lower : OracleSpec J}
    (impl : QueryImpl spec (OracleComp lower))
    (full : ∀ query, support (impl query) = Set.univ) (work : OracleComp spec A) :
    support (simulateQ impl work) = support work := by
  induction work using OracleComp.inductionOn with
  | pure reply => simp only [simulateQ_pure, support_pure]
  | query_bind query next ih =>
    ext value
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff, full, ih,
      Set.mem_univ, mem_support_query]

private theorem point_uniform_support {A : Type} (work : OracleComp (EntryPointSpec n) A) :
    support (simulateQ entryPointUniform work) = support work := by
  apply full_simulation_support entryPointUniform _ work
  intro query
  rcases query with effect | point
  · simp only [entryPointUniform, support_query]
  · change support (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins
      (n := n) ($ᵗ PqxdhServerAuthKeySchedule.Output)) = Set.univ
    exact (coins_support _).trans (support_uniformSample _)

private theorem fixed_source_supported {S A : Type}
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (OracleComp (EntryPointSpec n)) A)
    (before : S) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (result : A × (S × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs (fun (_ : Unit) => work) ()).run (before, allocator))) :
    (result.1, result.2.1) ∈ support (simulateQ entryPointUniform (work.run before)) := by
  simp only [entryFixedHandler, StateT.run, support_map] at reached
  obtain ⟨inner, inside, same⟩ := reached
  have source : inner.1 ∈ support (work.run before) := by
    apply OracleComp.support_simulateQ_run'_subset (entryPointFixed outputs) _ allocator
    rw [StateT.run'_eq, support_map]
    exact ⟨inner, inside, rfl⟩
  rw [point_uniform_support]
  have pair := congrArg (fun result => (result.1, result.2.1)) same
  simpa only using pair ▸ source


private theorem state_map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  change (work before >>= fun result => pure (f result.1, result.2)) = _
  rw [bind_pure_comp]
  rfl

private theorem fixed_forward_run {S A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : S) (alloc : RegistrationNativeG3FirstTouch.Alloc n) :
    (entryFixedHandler outputs (fun (_ : Unit) => entryPointLift work) ()).run (before, alloc) =
      (fun result => (result.1, (result.2, alloc))) <$> work.run before := by
  have actual := congrArg (fun distribution =>
    (fun result : (A × S) × RegistrationNativeG3FirstTouch.Alloc n => (result.1.1, (result.1.2, result.2))) <$> distribution)
    (entry_point_fixed_env outputs (work.run before) alloc)
  simpa only [entryFixedHandler, entryPointLift, StateT.run, Functor.map_map] using actual

private theorem fixed_forward_supported {S A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : S) (alloc : RegistrationNativeG3FirstTouch.Alloc n)
    (result : A × (S × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs (fun (_ : Unit) => entryPointLift work) ()).run (before, alloc))) :
    ∃ actual ∈ support (work.run before), result = (actual.1, (actual.2, alloc)) := by
  rw [fixed_forward_run, support_map] at reached
  obtain ⟨actual, called, same⟩ := reached
  exact ⟨actual, called, same.symm⟩



section Beacon
variable {I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)

/-- The actual Finish preparation has no seed-sensitive effects, including its active aborted.ok branch and every authentication refusal. -/
theorem beacon_prepare_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail setup index packet).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail setup index packet).run before :=
  hidden_free_seed seeds _ (beacon_prepare_attempt_free .server setup index packet before)
    (beacon_prepare_attempt_free .beacon setup index packet before)

/-- The complete concrete/overflow post branch is seed-neutral for every ready/failure shape and actual output. -/
theorem beacon_known_post_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail none setup wire index owner ready output).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail none setup wire index owner ready output).run before :=
  hidden_free_seed seeds _
    (by simpa only [Option.isSome_none, Bool.false_eq_true, and_false, reduceIte] using
      beacon_post_attempt_bound .server none setup wire index owner ready output before)
    (by simpa only [Option.isSome_none, Bool.false_eq_true, and_false, reduceIte] using
      beacon_post_attempt_bound .beacon none setup wire index owner ready output before)

/-- At the actual completed ready query, the internal received-reference and coverage facts supply the cached output. The seed graph then identifies the exact assigned kernel; no caller success premise is used. -/
theorem beacon_post_assigned_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (entry : State n mlSource KemSK P) (coverage : EntryCoverage entry) (graph : EntrySeedsAgree seeds entry)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (received : ready.reference ∈ entry.inFlight)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail
        (slotOf true entry ready.reference) setup wire index owner (.ok (some ready))
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac entry.entries (.ok (some ready)))).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail none setup wire index owner (.ok (some ready))
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac entry.entries (.ok (some ready)))).run before := by
  cases assigned : slotOf true entry ready.reference with
  | none => exact beacon_known_post_seed setup wire seeds index owner (.ok (some ready)) _ before
  | some slot =>
    have atom : ready.reference.word = .atom := by
      cases word : ready.reference.word with
      | literal bytes => simp only [slotOf, word, reduceCtorEq] at assigned
      | atom => rfl
    obtain ⟨output, cached⟩ := coverage ready.reference received atom
    have lookupEq : lookup setup.source setup.hmac entry.entries ready.reference = some output := by
      simpa only [lookup, atom] using cached
    exact beacon_entries_post_seed setup wire seeds entry entry ⟨rfl, fun _ => rfl⟩ index owner ready before output slot
      lookupEq received assigned graph

end Beacon

section Driver
variable (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
local notation "driver" => entryPointDriver source hmac (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old)

private theorem fixed_driver_seed_step
    (neutral : ∀ query before, simulateQ (seedEffects seeds) ((old query).run before) = (old query).run before)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : State n mlSource KemSK P) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    simulateQ (seedEffects seeds) ((entryFixedHandler outputs driver query).run (before, allocator)) =
      (entryFixedHandler outputs driver query).run (before, allocator) := by
  rcases query with selected | query
  · exact fixed_receive_seed outputs seeds source hmac selected before allocator
  · change simulateQ (seedEffects seeds)
      ((entryFixedHandler outputs (fun (_ : Unit) => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query)) ()).run (before, allocator)) =
      (entryFixedHandler outputs (fun (_ : Unit) => entryPointLift
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query)) ()).run (before, allocator)
    simp only [fixed_forward_run]
    change simulateQ (seedEffects seeds)
      ((fun result => (result.1, (result.2, allocator))) <$>
        ((fun result => (result.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before result.2)) <$>
            (old query).run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before))) = _
    rw [simulateQ_map, simulateQ_map, neutral]
    rfl

/-- The entire original adaptive fixed driver is seed-neutral whenever its actual old callback is seed-neutral. The actual Server and Beacon agreements supply that callback fact without a phase or arrival-order premise. -/
theorem fixed_driver_seed {A : Type}
    (neutral : ∀ query before, simulateQ (seedEffects seeds) ((old query).run before) = (old query).run before)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (before : State n mlSource KemSK P) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    simulateQ (seedEffects seeds) ((simulateQ (entryFixedHandler outputs driver) work).run (before, allocator)) =
      (simulateQ (entryFixedHandler outputs driver) work).run (before, allocator) :=
  simulateQ_StateT_compose (entryFixedHandler outputs driver) (seedEffects seeds) (entryFixedHandler outputs driver)
    (fun query current => fixed_driver_seed_step outputs seeds source hmac old neutral query current.1 current.2)
    work (before, allocator)

omit seeds in
private theorem fixed_beacon_rooted
    (hold : OldStep (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old)
      (fun _ => True) (fun _ _ => True))
    (authenticated : registration.AuthenticatedResponse)
    (before : State n mlSource KemSK P) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((simulateQ (entryFixedHandler outputs driver)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run (before, allocator))) :
    FlightOutcomeRooted result.2.1 result.1 := by
  rcases result with ⟨reply, after, afterAlloc⟩
  rw [entry_fixed_nested] at reached
  have original := fixed_source_supported outputs
    (simulateQ driver (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)) before allocator (reply, (after, afterAlloc)) reached
  rw [entry_point_driver_source] at original
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission at original
  cases started : agreement.begin_beacon_agreement authenticated with
  | fail error =>
    simp only [started, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at original
    cases original
    trivial
  | div =>
    simp only [started, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at original
    cases original
    trivial
  | ok phase =>
    simp only [started] at original
    exact (world_drive _ (fun _ => True) (fun _ _ => True) source hmac hold (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      9 ⟨phase, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ before trivial trivial
      (reply, after) original).2.2.2.2

end Driver
private theorem fixed_tap_run {I S L : Type} {spec : OracleSpec I} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (note : (query : spec.Domain) → S → spec.Range query → L → L)
    (query : spec.Domain) (before : S) (log : L) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    (entryFixedHandler outputs (fun query => tap (impl query) (note query)) query).run ((before, log), allocator) =
      (fun result => (result.1, ((result.2.1, note query before result.1 log), result.2.2))) <$>
        (entryFixedHandler outputs impl query).run (before, allocator) := by
  simp only [entryFixedHandler, tap, StateT.run, simulateQ_map, state_map_apply, Functor.map_map,
    Prod.map_def, id_eq]

private theorem fixed_forward_query {I S : Type} {spec : OracleSpec I} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (query : spec.Domain) (before : S) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    (entryFixedHandler outputs (fun query => entryPointLift (impl query)) query).run (before, allocator) =
      (fun result => (result.1, (result.2, allocator))) <$> (impl query).run before := by
  have actual := congrArg (fun distribution =>
    (fun result : (spec.Range query × S) × RegistrationNativeG3FirstTouch.Alloc n => (result.1.1, (result.1.2, result.2))) <$> distribution)
    (entry_point_fixed_env outputs ((impl query).run before) allocator)
  simpa only [entryFixedHandler, entryPointLift, StateT.run, Functor.map_map] using actual

private theorem fixed_constant_log {I S L A : Type} {spec : OracleSpec I}
    (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n)))) (work : OracleComp spec A)
    (before : S) (log : L) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    (fun result => (result.1, ((result.2.1, log), result.2.2))) <$>
        (simulateQ (entryFixedHandler outputs impl) work).run (before, allocator) =
      (simulateQ (entryFixedHandler outputs (fun query => tap (impl query) (fun _ _ log => log))) work).run
        ((before, log), allocator) := by
  have actual := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (entryFixedHandler outputs impl) (entryFixedHandler outputs (fun query => tap (impl query) (fun _ _ log => log)))
    (fun state : S × RegistrationNativeG3FirstTouch.Alloc n => ((state.1, log), state.2))
    (fun query current => by
      rcases current with ⟨entered, alloc⟩
      rw [fixed_tap_run]
      rfl) work (before, allocator)
  exact actual

private theorem assigned_frame (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (before after : State n mlSource KemSK P) (alloc : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before alloc)
    (entries : after.entries = before.entries) (flight : after.inFlight = before.inFlight) :
    AssignedMemo seeds after alloc := by
  constructor
  · have kept := prior.1
    unfold EntryFixedInvariant EntryCoverage EntryMemoSupported entryPoints at kept ⊢
    simpa only [entries, flight] using kept
  · have kept := prior.2
    unfold EntrySeedsAgree at kept ⊢
    simpa only [entries, flight, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf] using kept

section Staging
variable {I : Type} {base : OracleSpec I}
variable (outputs : RegistrationNativeG3FirstTouch.Table n)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (index : Nat) (packet : Option registration.ResponsePacket)
local notation "handler" hide => ghostPointFinishHandler hide setup.hmac old setup wire index packet

private theorem fixed_prepare_run
    (hide : State n mlSource KemSK P → Key → Option (Slot n))
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    (entryFixedHandler outputs (handler hide) (.inl ())).run ((before, log), allocator) =
      (fun actual => (actual.1,
        ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before actual.2, log), allocator))) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail setup index packet).run
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before) := by
  change (entryFixedHandler outputs (fun query => tap (entryPointLift
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler hide setup.hmac old setup wire index packet query))
      (fun entered _ log => finishNote index entered query log)) (.inl ())).run ((before, log), allocator) = _
  rw [fixed_tap_run, fixed_forward_query]
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler, StateT.run,
    Functor.map_map, finishNote]

private theorem fixed_finish_driver_run {A : Type}
    (hide : State n mlSource KemSK P → Key → Option (Slot n))
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    (simulateQ (fun query => entryFixedHandler outputs (handler hide) (.inr (owner, oneTime, .inl query))) work).run
        ((before, log), allocator) =
      (fun result => (result.1, ((result.2.1, log), result.2.2))) <$>
        (simulateQ (entryFixedHandler outputs (entryPointDriver setup.source setup.hmac
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld (old owner oneTime)))) work).run
            (before, allocator) := by
  have source : (fun query => entryFixedHandler outputs (handler hide) (.inr (owner, oneTime, .inl query))) =
      entryFixedHandler outputs (fun query => tap (entryPointDriver setup.source setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld (old owner oneTime)) query) (fun _ _ log => log)) := by
    funext query current
    rfl
  rw [source]
  exact (fixed_constant_log outputs _ work before log allocator).symm

private theorem fixed_finish_post_run
    (hide : State n mlSource KemSK P → Key → Option (Slot n))
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    (entryFixedHandler outputs (handler hide) (.inr (owner, oneTime, .inr ready))).run ((before, log), allocator) =
      (fun actual => (actual.1,
        ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before actual.2,
          finishNote index before (.inr (owner, oneTime, .inr ready)) log), allocator))) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot hide before ready)
          setup wire index owner ready
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac before.entries ready)).run
            (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before) := by
  change (entryFixedHandler outputs (fun query => tap (entryPointLift
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler hide setup.hmac old setup wire index packet query))
      (fun entered _ log => finishNote index entered query log)) (.inr (owner, oneTime, .inr ready))).run ((before, log), allocator) = _
  rw [fixed_tap_run, fixed_forward_query]
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler, StateT.run, Functor.map_map]

private theorem fixed_prepare_assigned (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (hide : State n mlSource KemSK P → Key → Option (Slot n))
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) (result)
    (reached : result ∈ support ((entryFixedHandler outputs (handler hide) (.inl ())).run ((before, log), allocator))) :
    AssignedMemo seeds result.2.1.1 result.2.2 := by
  rw [fixed_prepare_run, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact assigned_frame seeds before _ allocator prior rfl rfl

private theorem fixed_prepare_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    simulateQ (seedEffects seeds)
      ((entryFixedHandler outputs (handler (slotOf true)) (.inl ())).run ((before, log), allocator)) =
      (entryFixedHandler outputs (handler (slotOf false)) (.inl ())).run ((before, log), allocator) := by
  rw [fixed_prepare_run, fixed_prepare_run, simulateQ_map, beacon_prepare_seed]

private theorem fixed_finish_post_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator)
    (origin : ∀ selected, ready = .ok (some selected) → selected.reference ∈ before.inFlight) :
    simulateQ (seedEffects seeds)
      ((entryFixedHandler outputs (handler (slotOf true)) (.inr (owner, oneTime, .inr ready))).run ((before, log), allocator)) =
      (entryFixedHandler outputs (handler (slotOf false)) (.inr (owner, oneTime, .inr ready))).run ((before, log), allocator) := by
  have actual : simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot (slotOf true) before ready)
        setup wire index owner ready
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac before.entries ready)).run
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before)) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot (slotOf false) before ready)
        setup wire index owner ready
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source setup.hmac before.entries ready)).run
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before) := by
    cases ready with
    | fail error => exact beacon_known_post_seed setup wire seeds index owner (.fail error) _ _
    | div => exact beacon_known_post_seed setup wire seeds index owner .div _ _
    | ok found => cases found with
      | none => exact beacon_known_post_seed setup wire seeds index owner (.ok none) _ _
      | some selected =>
        exact beacon_post_assigned_seed setup wire seeds before prior.1.1 prior.2 index owner selected (origin selected rfl) _
  rw [fixed_finish_post_run, fixed_finish_post_run, simulateQ_map, actual]

end Staging

private theorem rooted_completion (before : State n mlSource KemSK P)
    (outcome : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (rooted : FlightOutcomeRooted before outcome) :
    ∀ selected, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion outcome = .ok (some selected) →
      selected.reference ∈ before.inFlight := by
  intro selected same
  cases outcome with
  | fail error => cases same
  | div => cases same
  | ok outcome => cases outcome with
    | native frame => cases same
    | completed word completed => cases completed with
      | rejected previous => cases same
      | server ready => cases same
      | beacon ready =>
        cases same
        exact rooted

section Complete
variable {I : Type} {base : OracleSpec I}
variable (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (index : Nat) (packet : Option registration.ResponsePacket)
local notation "handler" hide => ghostPointFinishHandler hide setup.hmac old setup wire index packet
include table

/-- The complete original decorated Finish has its exact known source after seed materialization. The original controller supplies the actual supported driver completion and its received reference internally; the early note and all failure/refusal branches remain unchanged. -/
theorem ghost_fixed_finish_seed
    (neutral : ∀ owner oneTime query before, simulateQ (seedEffects seeds) ((old owner oneTime query).run before) =
      (old owner oneTime query).run before)
    (good : BeaconOld old)
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) :
    simulateQ (seedEffects seeds)
      ((simulateQ (entryFixedHandler outputs (handler (slotOf true)))
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run ((before, log), allocator)) =
      (simulateQ (entryFixedHandler outputs (handler (slotOf false)))
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run ((before, log), allocator) := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.client_run,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.client_run,
    simulateQ_bind, fixed_prepare_seed]
  apply OracleComp.bind_congr_of_forall_mem_support
  rintro ⟨prepared, ⟨⟨current, currentLog⟩, allocated⟩⟩ reached
  have held := fixed_prepare_assigned outputs setup wire old index packet seeds (slotOf false)
    before log allocator prior (prepared, ((current, currentLog), allocated)) reached
  cases prepared with
  | finished result => rfl
  | authenticated owner oneTime authenticated =>
    dsimp only
    rw [simulateQ_bind, fixed_finish_driver_run, fixed_finish_driver_run, simulateQ_map,
      fixed_driver_seed outputs seeds setup.source setup.hmac (old owner oneTime) (neutral owner oneTime)]
    apply OracleComp.bind_congr_of_forall_mem_support
    intro middle supported
    rw [support_map] at supported
    obtain ⟨actual, called, rfl⟩ := supported
    have graph := entry_driver_assigned outputs seeds table setup.source setup.hmac (old owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
      current allocated held actual called
    have rooted := fixed_beacon_rooted outputs setup.source setup.hmac (old owner oneTime) (good owner oneTime)
      authenticated current allocated actual called
    exact fixed_finish_post_seed outputs setup wire old index packet seeds owner oneTime
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion actual.1)
      actual.2.1 currentLog actual.2.2 graph (rooted_completion actual.2.1 actual.1 rooted)

end Complete

/-- The actual Beacon agreement discharges all local source/rooting facts of the complete Finish comparison, for either exposed flag and arbitrary arrival order. -/
theorem ghost_actual_finish_seed {I : Type} {base : OracleSpec I}
    (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n mlSource KemSK P) (log : Log n) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) :
    simulateQ (seedEffects seeds)
      ((simulateQ (entryFixedHandler outputs (ghostPointFinishHandler (slotOf true) setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed)
        setup wire index packet)) RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run ((before, log), allocator)) =
      (simulateQ (entryFixedHandler outputs (ghostPointFinishHandler (slotOf false) setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed)
        setup wire index packet)) RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run ((before, log), allocator) :=
  ghost_fixed_finish_seed outputs seeds table setup wire
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed)
    index packet (agreement_beacon_seed setup selected pairs publicKey challenge exposed seeds)
    (beacon_old setup selected pairs publicKey challenge exposed) before log allocator prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_prepare_attempt_free]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_known_post_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_known_post_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_known_post_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_post_attempt_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_post_assigned_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_post_assigned_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_post_assigned_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_entries_post_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_driver_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_driver_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_driver_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_receive_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_finish_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_finish_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_finish_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_drive]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_actual_finish_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_actual_finish_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_actual_finish_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.agreement_beacon_seed]
