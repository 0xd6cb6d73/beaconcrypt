-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditEntryPointSource

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! The actual outer entry memo and the private first-touch allocator/cache form one internal adaptive invariant. The original source is recovered by projecting out only this sampler bookkeeping, including concrete overflow. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State lookup remember)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- The actual outer memo has both coverage directions, the complete inner allocator agrees with D2, and every as-yet-unassigned slot is empty. -/
def EntryPointInvariant (before : State n mlSource KemSK P) (aux : EntryPointAux n) : Prop :=
  EntryCoverage before ∧ EntryMemoSupported before ∧ aux.1 = pointAlloc (entryPoints before) ∧
    ∀ slot : Slot n, (entryPoints before).length ≤ slot.val → aux.2 slot = none

private theorem receive_point_body
  (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
  (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
  (before : State n mlSource KemSK P) : (entryReceivePoint source hmac query).run before =
    if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) then
      match lookup source hmac before.entries
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
      | some output => pure (true, remember
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) output before)
      | none => (fun output => (true, remember
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) output before)) <$>
          OracleComp.lift ((EntryPointSpec n).query
            (.inr (message (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)).toList))
    else pure (false, before) := rfl

/-- Under the internally maintained memo/allocator invariant, the stateful point interpretation gives exactly the original receive free program after dropping only its private auxiliary state. -/
theorem entry_receive_lazy_source
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux) :
    Prod.fst <$> (simulateQ entryPointLazy ((entryReceivePoint source hmac query).run before)).run aux =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive source hmac query).run before := by
  rcases aux with ⟨allocation, cache⟩
  rcases holds with ⟨covered, supported, allocated, free⟩
  change allocation = pointAlloc (entryPoints before) at allocated
  subst allocation
  rw [receive_point_body]
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1)
  · rw [ite_eq_left admitted]
    cases cached : lookup source hmac before.entries
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
    | some output =>
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive, StateT.run,
        admitted, reduceIte, cached]
    | none =>
      have atom : (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2).word = .atom := by
        cases word : (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2).word with
        | literal value => simp only [lookup, word, reduceCtorEq] at cached
        | atom => rfl
      have law := entry_point_lazy_fresh (entryPoints before)
        (message (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)).toList
        (atom_miss_new_point source hmac before _ atom covered cached) cache free
      have mapped := congrArg (fun work : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n
          (PqxdhServerAuthKeySchedule.Output × RegistrationNativeG3FirstTouch.Alloc n) =>
        (fun result => (true, remember (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)
          result.1 before)) <$> work) law
      simp only [Functor.map_map, Prod.map_fst, id_eq] at mapped
      simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map]
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive, StateT.run,
        admitted, reduceIte, cached]
      convert mapped using 1
      rfl
  · rw [ite_eq_right admitted]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive, StateT.run,
      admitted, reduceIte]

/-- The actual empty outer memo and empty auxiliary sampler establish the complete invariant for any unchanged surrounding entry frame. -/
theorem entry_point_invariant_initial (before : State n mlSource KemSK P) :
    EntryPointInvariant {before with entries := fun _ => none, inFlight := []}
      (PqxdhRegistrationJointKemSecondEntry.emptyAlloc, ∅) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro reference received
    cases received
  · intro point output found
    cases found
  · rfl
  · intro slot _
    rfl

/-- Every supported original receive branch preserves both directions of the outer memo invariant, the exact D2 allocator, and the fresh-slot cache invariant. Overflow retains its actual full answer in the outer memo. -/
theorem entry_receive_lazy_invariant
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux)
    (result : (Bool × State n mlSource KemSK P) × EntryPointAux n)
    (reached : result ∈ support ((simulateQ entryPointLazy ((entryReceivePoint source hmac query).run before)).run aux)) :
    EntryPointInvariant result.1.2 result.2 := by
  rcases aux with ⟨allocation, cache⟩
  rcases holds with ⟨covered, supported, allocated, free⟩
  change allocation = pointAlloc (entryPoints before) at allocated
  subst allocation
  rw [receive_point_body] at reached
  split at reached
  · cases cached : lookup source hmac before.entries
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) with
    | some output =>
      simp only [cached, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      cases reached
      refine ⟨remember_entry_coverage _ output before covered, remember_memo_supported _ output before supported, ?_, ?_⟩
      · rw [entry_points_remember_hit source hmac before supported _ output cached]
      · rw [entry_points_remember_hit source hmac before supported _ output cached]
        exact free
    | none =>
      simp only [cached, simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at reached
      obtain ⟨draw, drawSupport, equal⟩ := reached
      cases equal
      change draw ∈ support (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins
        ((RegistrationNativeG3FirstTouch.lazySlots
          (.inr (message (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)).toList)).run
          (pointAlloc (n := n) (entryPoints before), cache))) at drawSupport
      have original := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_coins_support _ draw drawSupport
      have atom : (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2).word = .atom := by
        cases word : (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2).word with
        | literal value => simp only [lookup, word, reduceCtorEq] at cached
        | atom => rfl
      have actualPair : (draw.1, draw.2.1) ∈ support (Prod.map id Prod.fst <$>
          (RegistrationNativeG3FirstTouch.lazySlots
            (.inr (message (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)).toList)).run
            (pointAlloc (n := n) (entryPoints before), cache)) := by
        rw [support_map]
        exact ⟨draw, original, rfl⟩
      rw [point_alloc_lazy_fresh (entryPoints before)
        (message (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)).toList
        (atom_miss_new_point source hmac before _ atom covered cached) cache free] at actualPair
      simp only [support_map] at actualPair
      obtain ⟨output, _, projected⟩ := actualPair
      have postAlloc := (congrArg Prod.snd projected).symm
      refine ⟨remember_entry_coverage _ draw.1 before covered, remember_memo_supported _ draw.1 before supported, ?_, ?_⟩
      · rw [entry_points_remember_miss source hmac before _ atom covered cached draw.1]
        exact postAlloc
      · exact entry_miss_cache_free source hmac before _ atom covered cached cache free draw original
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact ⟨covered, supported, rfl, free⟩

/-- Changes to the actual surrounding entry frame retain the sampler invariant whenever the two memo coordinates themselves are unchanged. This is a local structural fact. -/
theorem entry_point_invariant_frame (before after : State n mlSource KemSK P) (aux : EntryPointAux n)
    (holds : EntryPointInvariant before aux) (entries : after.entries = before.entries)
    (flight : after.inFlight = before.inFlight) : EntryPointInvariant after aux := by
  unfold EntryPointInvariant EntryCoverage EntryMemoSupported entryPoints at *
  simpa only [entries, flight] using holds

/-- The actual old/prefix/post tail restoration retains both private memo coordinates and the entire sampler invariant. -/
theorem entry_point_invariant_tail (before : State n mlSource KemSK P) (aux : EntryPointAux n)
    (holds : EntryPointInvariant before aux)
    (value : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    EntryPointInvariant
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before value) aux :=
  entry_point_invariant_frame before _ aux holds rfl rfl

/-- Execute the point-naming compiler while retaining its private sampler state beside the complete original entry state. -/
noncomputable def entryPointRunHandler {ι S : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n)))) :
    QueryImpl spec (StateT (S × EntryPointAux n)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ entryPointLazy ((impl query).run before.1)).run before.2

/-- Removing the private sampler from the combined-state handler is exactly the first projection of its nested interpretation. -/
theorem point_run_projection {ι S : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n))))
    (query : spec.Domain) (current : S × EntryPointAux n) :
    Prod.map id Prod.fst <$> (entryPointRunHandler impl query).run current =
      Prod.fst <$> (simulateQ entryPointLazy ((impl query).run current.1)).run current.2 := by
  simp only [entryPointRunHandler, StateT.run, Functor.map_map]
  rfl

/-- An unchanged original stateful effect program has its exact full result and state after private sampler projection. -/
theorem point_lift_projection {A S : Type}
    (work : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : S) (aux : EntryPointAux n) :
    Prod.fst <$> (simulateQ entryPointLazy ((entryPointLift work).run before)).run aux = work.run before := by
  change Prod.fst <$> (simulateQ entryPointLazy (simulateQ entryPointEnv (work.run before))).run aux = _
  rw [entry_point_lazy_env]
  simp only [Functor.map_map]
  exact id_map _

private theorem point_lift_tail_keeps {A : Type}
    (work : StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux)
    (result : A × (State n mlSource KemSK P × EntryPointAux n))
    (reached : result ∈ support ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ entryPointLazy (simulateQ entryPointEnv
        ((fun result => (result.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before result.2)) <$>
          work.run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before)))).run aux)) :
    EntryPointInvariant result.2.1 result.2.2 := by
  rw [entry_point_lazy_env] at reached
  simp only [Functor.map_map, support_map] at reached
  obtain ⟨tail, _, equal⟩ := reached
  cases equal
  exact entry_point_invariant_tail before aux holds tail.2

section Driver
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
variable (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
  (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))

private theorem driver_point_keeps
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (current : State n mlSource KemSK P × EntryPointAux n)
    (holds : EntryPointInvariant current.1 current.2)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (State n mlSource KemSK P × EntryPointAux n))
    (reached : result ∈ support ((entryPointRunHandler
      (entryPointDriver source hmac (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old)) query).run current)) :
    EntryPointInvariant result.2.1 result.2.2 := by
  rcases current with ⟨before, aux⟩
  rcases query with selected | query
  · change result ∈ support ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ entryPointLazy ((entryReceivePoint source hmac selected).run before)).run aux) at reached
    rw [support_map] at reached
    obtain ⟨draw, supported, equal⟩ := reached
    cases equal
    exact entry_receive_lazy_invariant source hmac selected before aux holds draw supported
  · change result ∈ support ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ entryPointLazy (simulateQ entryPointEnv
        ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query).run before))).run aux) at reached
    rw [entry_point_lazy_env] at reached
    simp only [Functor.map_map, support_map] at reached
    obtain ⟨draw, supported, equal⟩ := reached
    cases equal
    change draw ∈ support ((fun result => (result.1,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before result.2)) <$>
      (old query).run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before)) at supported
    rw [support_map] at supported
    obtain ⟨tail, _, equal⟩ := supported
    cases equal
    exact entry_point_invariant_tail before aux holds tail.2

private theorem driver_point_source
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (current : State n mlSource KemSK P × EntryPointAux n)
    (holds : EntryPointInvariant current.1 current.2) :
    Prod.map id Prod.fst <$> (entryPointRunHandler
      (entryPointDriver source hmac (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old)) query).run current =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old) query).run current.1 := by
  rw [point_run_projection]
  rcases query with selected | query
  · exact entry_receive_lazy_source source hmac selected current.1 current.2 holds
  · change Prod.fst <$> (simulateQ entryPointLazy (simulateQ entryPointEnv
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query).run current.1))).run current.2 = _
    rw [entry_point_lazy_env]
    simp only [Functor.map_map]
    convert (id_map ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query).run current.1)) using 1 <;> rfl

/-- The complete arbitrary adaptive old/presence driver has the literal original output and entry-state law after projecting away only the private sampler. Every supported compiled result retains the internal memo/allocator invariant. -/
theorem entry_point_driver_lazy {A : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux) :
    (Prod.map id Prod.fst <$> (simulateQ (entryPointRunHandler
        (entryPointDriver source hmac (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old))) work).run (before, aux) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old)) work).run before) ∧
    ∀ result ∈ support ((simulateQ (entryPointRunHandler
      (entryPointDriver source hmac (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old))) work).run (before, aux)),
      EntryPointInvariant result.2.1 result.2.2 := by
  constructor
  · exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
      (entryPointRunHandler (entryPointDriver source hmac (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old)))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old))
      (fun state => EntryPointInvariant state.1 state.2) Prod.fst
      (driver_point_keeps source hmac old) (driver_point_source source hmac old) work (before, aux) holds
  · exact OracleComp.simulateQ_run_preserves_inv_of_query
      (entryPointRunHandler (entryPointDriver source hmac (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old)))
      (fun state => EntryPointInvariant state.1 state.2) (driver_point_keeps source hmac old) work (before, aux) holds

end Driver

section Finish
variable {ι : Type} {base : OracleSpec ι}
variable (hide : State n mlSource KemSK P → Key → Option (Slot n)) (hmac : PqxdhSecretInputKdf.HmacSha512)
variable (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
  QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
    (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
variable (index : Nat) (packet : Option registration.ResponsePacket)

private theorem finish_point_keeps
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain)
    (current : State n mlSource KemSK P × EntryPointAux n) (holds : EntryPointInvariant current.1 current.2)
    (result : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Range query ×
      (State n mlSource KemSK P × EntryPointAux n))
    (reached : result ∈ support ((entryPointRunHandler
      (entryPointFinishHandler hide hmac old setup wire index packet) query).run current)) :
    EntryPointInvariant result.2.1 result.2.2 := by
  rcases current with ⟨before, aux⟩
  rcases query with initial | ⟨owner, oneTime, query | ready⟩
  · cases initial
    apply point_lift_tail_keeps
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail setup index packet) before aux holds result
    exact reached
  · exact driver_point_keeps setup.source hmac (old owner oneTime) query (before, aux) holds result reached
  · apply point_lift_tail_keeps
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot hide before ready)
        setup wire index owner ready
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source hmac before.entries ready))
      before aux holds result
    exact reached

private theorem finish_point_source
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain)
    (current : State n mlSource KemSK P × EntryPointAux n) (holds : EntryPointInvariant current.1 current.2) :
    Prod.map id Prod.fst <$> (entryPointRunHandler
      (entryPointFinishHandler hide hmac old setup wire index packet) query).run current =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
        hide hmac old setup wire index packet query).run current.1 := by
  rw [point_run_projection]
  rcases query with initial | ⟨owner, oneTime, query | ready⟩
  · cases initial
    exact point_lift_projection _ current.1 current.2
  · have driver := driver_point_source setup.source hmac (old owner oneTime) query current holds
    rw [point_run_projection] at driver
    exact driver
  · exact point_lift_projection _ current.1 current.2

/-- The complete actual Finish controller retains the original full output and entry-state law after removing only private sampler state. Its prefix, arbitrary driver and post phase all retain the internal adaptive invariant. -/
theorem entry_point_finish_lazy
    (before : State n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before aux) :
    (Prod.map id Prod.fst <$> (simulateQ (entryPointRunHandler
        (entryPointFinishHandler hide hmac old setup wire index packet))
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run (before, aux) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finish hide hmac old setup wire index packet).run before) ∧
    ∀ result ∈ support ((simulateQ (entryPointRunHandler
      (entryPointFinishHandler hide hmac old setup wire index packet))
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run (before, aux)),
      EntryPointInvariant result.2.1 result.2.2 := by
  constructor
  · exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
      (entryPointRunHandler (entryPointFinishHandler hide hmac old setup wire index packet))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler hide hmac old setup wire index packet)
      (fun state => EntryPointInvariant state.1 state.2) Prod.fst
      (finish_point_keeps hide hmac old setup wire index packet) (finish_point_source hide hmac old setup wire index packet)
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client (before, aux) holds
  · exact OracleComp.simulateQ_run_preserves_inv_of_query
      (entryPointRunHandler (entryPointFinishHandler hide hmac old setup wire index packet))
      (fun state => EntryPointInvariant state.1 state.2) (finish_point_keeps hide hmac old setup wire index packet)
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client (before, aux) holds

end Finish

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryPointInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryPointInvariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryPointInvariant excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_lazy_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_lazy_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_lazy_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_lazy_fresh]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_invariant_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_invariant_initial

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_invariant_initial excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_lazy_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_lazy_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_lazy_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.remember_entry_coverage]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_invariant_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_invariant_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_invariant_frame excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_invariant_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_invariant_tail

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_invariant_tail includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_invariant_frame]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointRunHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointRunHandler

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointRunHandler includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointLazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_driver_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_driver_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_driver_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_lazy_invariant]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_finish_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_finish_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_finish_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointFinishHandler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_run_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_run_projection

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_run_projection excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lift_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lift_projection

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_lift_projection excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]
