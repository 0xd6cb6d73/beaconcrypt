-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditGhostFixedWhole

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! The fixed table internally supplies the assigned seed at every hidden D2 reference. Source framing retains the graph across ordinary callbacks, including original concrete overflow and repeated old receipts. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- The internal fixed-table memo condition combines its actual D2/coverage invariant with the assigned World seed graph. It adds no global capacity or phase assumption. -/
def AssignedMemo (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (before : State n mlSource KemSK P)
    (alloc : RegistrationNativeG3FirstTouch.Alloc n) : Prop :=
  EntryFixedInvariant before alloc ∧ EntrySeedsAgree seeds before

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

/-- Every actual supported fixed receive preserves both memo/D2 and assigned-seed conditions. Hits, failed admission and complete concrete overflow are retained. -/
theorem entry_receive_assigned
    (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (alloc : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before alloc) (result)
    (reached : result ∈ support ((entryReceiveFixed outputs source hmac query).run (before, alloc))) :
    AssignedMemo seeds result.2.1 result.2.2 :=
  ⟨entry_receive_fixed_invariant outputs source hmac query before alloc prior.1 result reached,
    entry_receive_fixed_seeds outputs seeds table source hmac query before alloc prior.1 prior.2 result reached⟩

private theorem assigned_repeat (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (before after : State n mlSource KemSK P) (graph : EntrySeedsAgree seeds before)
    (entries : after.entries = before.entries) (key : Key) (old : key ∈ before.inFlight)
    (flight : after.inFlight = key :: before.inFlight) : EntrySeedsAgree seeds after := by
  intro reference received output cached slot assigned
  have prior : reference ∈ before.inFlight := by
    rw [flight, List.mem_cons] at received
    exact received.elim (fun same => same ▸ old) id
  have stable := slotOf_grows before after reference [key] flight prior
  apply graph reference prior output (entries ▸ cached) slot
  rw [← stable]
  exact assigned

private theorem assigned_take (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (handle : Nat) (before : State n mlSource KemSK P) (alloc : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before alloc) (live : FlightRefs before) :
    AssignedMemo seeds (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2 alloc := by
  have embedded : EntryPointInvariant before (alloc, ∅) :=
    ⟨prior.1.1, prior.1.2.1, prior.1.2.2, fun _ _ => rfl⟩
  have after := (take_point_invariant handle before (alloc, ∅) embedded live).1
  constructor
  · exact ⟨after.1, after.2.1, after.2.2.1⟩
  · rcases take_received handle before live with unchanged | ⟨key, flight, old⟩
    · exact (assigned_frame seeds before (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2 alloc prior rfl unchanged).2
    · exact assigned_repeat seeds before _ prior.2 rfl key old flight

private theorem tail_assigned {A : Type}
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (work : StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A)
    (before : State n mlSource KemSK P) (alloc : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before alloc) (result : A × State n mlSource KemSK P)
    (reached : result ∈ support ((fun result => (result.1,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.leave
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tailLens before result.2)) <$>
        work.run (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.tail before))) :
    AssignedMemo seeds result.2 alloc := by
  rw [support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact assigned_frame seeds before _ alloc prior rfl rfl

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


section Build
variable {I E : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]

/-- The actual arbitrary-hide Build retains the seed graph and fixed memo condition. Its only receipt change repeats the reference of the internally covered one-use token. -/
theorem entry_build_assigned
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (hide : State n mlSource KemSK P → Key → Option (Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reserve : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat) (application : Option (Slice U8))
    (before : State n mlSource KemSK P) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) (live : FlightRefs before)
    (result : RustM (Option (U64 × alloc.vec.Vec U8)) × State n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build hide setup credential view
      failure allocation erased reserve helper writer hmac handle application).run before)) :
    AssignedMemo seeds result.2 allocator ∧ FlightRefs result.2 := by
  have finalLive := (world_build_step hide setup credential view failure allocation erased reserve helper writer hmac handle application
    before live result reached).1
  have moved := assigned_take seeds handle before allocator prior live
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build, StateT.run, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact ⟨assigned_frame seeds
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2 _ allocator moved rfl rfl,
    finalLive⟩

end Build

section Side
variable (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
variable (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)

private theorem side_assigned
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request)
    (before : State n mlSource KemSK P) (aux : RegistrationNativeG3FirstTouch.Alloc n) (holds : AssignedMemo seeds before aux)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query × State n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side
      crypto verify reserveRegistration query).run before)) : AssignedMemo seeds result.2 aux := by
  cases query with
  | view =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, mem_support_pure_iff] at reached
    cases reached
    exact holds
  | tick =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, mem_support_pure_iff] at reached
    cases reached
    exact assigned_frame seeds before _ aux holds rfl rfl
  | pin =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, mem_support_pure_iff] at reached
    cases reached
    exact holds
  | authenticate pin packet =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, support_map] at reached
    obtain ⟨reply, _, equal⟩ := reached
    cases equal
    exact holds
  | reserve =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, support_map] at reached
    obtain ⟨reply, _, equal⟩ := reached
    cases equal
    exact assigned_frame seeds before _ aux holds rfl rfl

end Side

private theorem retained_assigned
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : State n mlSource KemSK P) (aux : RegistrationNativeG3FirstTouch.Alloc n) (holds : AssignedMemo seeds before aux)
    (result : RustM (Option Nat) × State n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready).run before)) :
    AssignedMemo seeds result.2 aux := by
  cases actual : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready before.front with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain, actual, StateT.run,
      mem_support_pure_iff] at reached
    cases reached
    exact holds
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain, actual, StateT.run,
      mem_support_pure_iff] at reached
    cases reached
    exact holds
  | ok returned =>
    rcases returned with ⟨index, front⟩
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain, actual, StateT.run,
      mem_support_pure_iff] at reached
    cases reached
    exact assigned_frame seeds before _ aux holds rfl rfl

section Driver
variable (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
local notation "driver" => entryPointDriver source hmac (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old)
include table

private theorem driver_assigned_step
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (current : State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds current.1 current.2)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs driver query).run current)) :
    AssignedMemo seeds result.2.1 result.2.2 := by
  rcases current with ⟨before, alloc⟩
  rcases query with selected | query
  · exact entry_receive_assigned outputs seeds table source hmac selected before alloc prior result reached
  · obtain ⟨actual, called, rfl⟩ := fixed_forward_supported outputs
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old query) before alloc result reached
    exact tail_assigned seeds (old query) before alloc prior actual called

/-- The complete original adaptive driver preserves the assigned-seed graph beside its actual fixed memo/allocator state. It imposes no phase or role-arrival order. -/
theorem entry_driver_assigned {A : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (before : State n mlSource KemSK P) (alloc : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before alloc) (result)
    (reached : result ∈ support ((simulateQ (entryFixedHandler outputs driver) work).run (before, alloc))) :
    AssignedMemo seeds result.2.1 result.2.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (entryFixedHandler outputs driver)
    (fun current => AssignedMemo seeds current.1 current.2)
    (driver_assigned_step outputs seeds table source hmac old) work (before, alloc) prior result reached

end Driver
section Accept
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
variable (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserve : StateT P ProbComp Bool)
local notation "pointAccept" => entryPointAcceptHandler source hmac old crypto verify reserve
include table

private theorem accept_assigned_step
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (current : State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds current.1 current.2)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query ×
      (State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs pointAccept query).run current)) :
    AssignedMemo seeds result.2.1 result.2.2 := by
  rcases current with ⟨before, allocator⟩
  rcases query with (query | ready) | query
  · exact driver_assigned_step outputs seeds table source hmac old query (before, allocator) prior result reached
  · obtain ⟨original, supported, rfl⟩ := fixed_forward_supported outputs
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler
        source hmac old crypto verify reserve (.inl (.inr ready))) before allocator result reached
    change original ∈ support (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready).run before)) at supported
    exact retained_assigned seeds ready before allocator prior original (count_coins_support _ original supported)
  · obtain ⟨original, supported, rfl⟩ := fixed_forward_supported outputs
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler
        source hmac old crypto verify reserve (.inr query)) before allocator result reached
    exact side_assigned seeds crypto verify reserve query before allocator prior original supported

/-- The assigned graph is preserved through every query of the original typed Accept. An arbitrary retain query needs only the memo frame; token liveness is restored at the complete controller boundary. -/
theorem entry_accept_assigned_memo
    (packet : registration.InitPacket) (before : State n mlSource KemSK P)
    (allocator : RegistrationNativeG3FirstTouch.Alloc n) (prior : AssignedMemo seeds before allocator)
    (result : RustM (Option Nat) × (State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs (fun (_ : Unit) =>
      entryPointAccept source hmac old crypto verify reserve packet) ()).run (before, allocator))) :
    AssignedMemo seeds result.2.1 result.2.2 := by
  have nested := entry_fixed_nested outputs pointAccept
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) before allocator
  change (simulateQ (entryFixedHandler outputs pointAccept)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run (before, allocator) =
    (entryFixedHandler outputs (fun (_ : Unit) => entryPointAccept source hmac old crypto verify reserve packet) ()).run
      (before, allocator) at nested
  rw [← nested] at reached
  exact OracleComp.simulateQ_run_preserves_inv_of_query (entryFixedHandler outputs pointAccept)
    (fun current => AssignedMemo seeds current.1 current.2)
    (accept_assigned_step outputs seeds table source hmac old crypto verify reserve)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)
    (before, allocator) prior result reached

end Accept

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

section AcceptCompletion
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
variable (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserve : StateT P ProbComp Bool)
include table

/-- The complete actual fixed-table Accept retains assigned seeds and live references. The original ServerOld premise is supplied internally by its actual agreement callback during family composition. -/
theorem entry_accept_assigned
    (hold : ServerOld old) (packet : registration.InitPacket)
    (before : State n mlSource KemSK P) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) (live : FlightRefs before)
    (result : RustM (Option Nat) × (State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs (fun (_ : Unit) =>
      entryPointAccept source hmac old crypto verify reserve packet) ()).run (before, allocator))) :
    AssignedMemo seeds result.2.1 result.2.2 ∧ FlightRefs result.2.1 := by
  have original := fixed_source_supported outputs
    (entryPointAccept source hmac old crypto verify reserve packet) before allocator result reached
  rw [entry_point_accept_source] at original
  exact ⟨entry_accept_assigned_memo outputs seeds table source hmac old crypto verify reserve
    packet before allocator prior result reached,
    (world_accept_step source hmac old crypto verify reserve hold packet before live _ original).1⟩

end AcceptCompletion
section Finish
variable {ι : Type} {base : OracleSpec ι}
variable (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
    (hide : State n mlSource KemSK P → Key → Option (Slot n)) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket)
local notation "pointFinish" => entryPointFinishHandler hide hmac old setup wire index packet
include table

private theorem finish_assigned_step
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain)
    (current : State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds current.1 current.2)
    (result : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Range query ×
      (State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs pointFinish query).run current)) :
    AssignedMemo seeds result.2.1 result.2.2 := by
  rcases current with ⟨before, allocator⟩
  rcases query with initial | ⟨owner, oneTime, query | ready⟩
  · cases initial
    obtain ⟨actual, called, rfl⟩ := fixed_forward_supported outputs
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
        hide hmac old setup wire index packet (.inl ())) before allocator result reached
    exact tail_assigned seeds
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail setup index packet)
      before allocator prior actual called
  · exact driver_assigned_step outputs seeds table setup.source hmac (old owner oneTime)
      query (before, allocator) prior result reached
  · obtain ⟨actual, called, rfl⟩ := fixed_forward_supported outputs
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
        hide hmac old setup wire index packet (.inr (owner, oneTime, .inr ready))) before allocator result reached
    exact tail_assigned seeds
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot hide before ready)
        setup wire index owner ready
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source hmac before.entries ready))
      before allocator prior actual called

/-- The complete original Finish preserves the assigned-seed graph and live-token coverage for arbitrary hide. Prefix, failed opening, early ready queries and refused installation all retain their original effects. -/
theorem entry_finish_assigned
    (before : State n mlSource KemSK P) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (prior : AssignedMemo seeds before allocator) (live : FlightRefs before)
    (result : RustM (Option Pqxdh.Bytes) × (State n mlSource KemSK P × RegistrationNativeG3FirstTouch.Alloc n))
    (reached : result ∈ support ((entryFixedHandler outputs (fun (_ : Unit) =>
      entryPointFinish hide hmac old setup wire index packet) ()).run (before, allocator))) :
    AssignedMemo seeds result.2.1 result.2.2 ∧ FlightRefs result.2.1 := by
  have original := fixed_source_supported outputs
    (entryPointFinish hide hmac old setup wire index packet) before allocator result reached
  rw [entry_point_finish_source] at original
  refine ⟨?_, world_finish_flight_refs hide hmac old setup wire index packet before live _ original⟩
  have nested := entry_fixed_nested outputs pointFinish
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client before allocator
  change (simulateQ (entryFixedHandler outputs pointFinish)
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run (before, allocator) =
    (entryFixedHandler outputs (fun (_ : Unit) => entryPointFinish hide hmac old setup wire index packet) ()).run
      (before, allocator) at nested
  rw [← nested] at reached
  exact OracleComp.simulateQ_run_preserves_inv_of_query (entryFixedHandler outputs pointFinish)
    (fun current => AssignedMemo seeds current.1 current.2)
    (finish_assigned_step outputs seeds table hide hmac old setup wire index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client (before, allocator) prior result reached

end Finish
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.AssignedMemo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.AssignedMemo

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.AssignedMemo excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_seeds]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_build_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_build_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_build_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_received]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_driver_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_driver_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_driver_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_assigned]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_accept_assigned_memo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_accept_assigned_memo

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_accept_assigned_memo includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_assigned]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_accept_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_accept_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_accept_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_accept_step]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_finish_assigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_finish_assigned

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_finish_assigned includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_finish_flight_refs]
