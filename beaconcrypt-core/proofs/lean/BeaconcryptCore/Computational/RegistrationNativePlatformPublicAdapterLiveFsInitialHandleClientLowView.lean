-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandleRead
/-! The admitted initial challenge retains the actual pre-Build public view alongside the callback reply. Exact source and realization laws preserve that view and every reached client/Word state, with no extra getter or callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope isSend)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Info Roots last toObs)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (Snapshot mapSnapshot sourceSnapshot)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (Roster roster)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (ClientRoots lastFixed)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (ClientInv NonRead)
open ratchet (RatchetChain)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type} {n : Nat}

/-- Exactly one view and one actual callback return both the ordinary reply and pre-call view. -/
noncomputable def lowViewG {Root ObsT : Type} (lastOf : ObsT → Option Root) (scope : Option Scope)
    (query : Low.Domain) : StateT (StateG Root source KemSK)
      (OracleComp (VSpec Root ObsT source KemSK)) (Low.Range query × View Root) := fun before => do
  let view ← (VSpec Root ObsT source KemSK).query .view
  let result ← (VSpec Root ObsT source KemSK).query (.low view.parsed query)
  pure ((result.1, view), afterLowG lastOf scope query result.1 result.2 view before)

/-- Forgetting only the returned pre-call view gives the original complete low callback. -/
theorem lowG_lowViewG {Root ObsT : Type} (lastOf : ObsT → Option Root) (scope : Option Scope)
    (query : Low.Domain) (before : StateG Root source KemSK) :
    Prod.map Prod.fst id <$> (lowViewG lastOf scope query).run before = (lowG lastOf scope query).run before := by
  simp only [lowViewG, lowG, StateT.run, map_bind, map_pure]
  rfl

private theorem mapRoots_unmap (roots : ClientRoots) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.mapRoots id (unmap roots) = roots := by
  funext owner
  cases h : roots owner <;> simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.mapRoots, unmap, h,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.mapInfo]

private theorem mapSnapshot_id (snapshot : Snapshot RatchetChain) : mapSnapshot id snapshot = snapshot := by
  obtain ⟨scope, depth, origin, roster⟩ := snapshot
  cases origin <;> rfl

private theorem roots_source (query : Low.Domain) (reply : Low.Range query) (obs : Obs)
    (opening : RegistrationNativeKemServerState.State n source) (roots : ClientRoots) :
    unmap (RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate query reply obs opening roots) =
      updateG query reply (lastFixed obs) (RegistrationNativePlatformPublicAdapterLiveFsServerView.tokenRoot opening) (unmap roots) := by
  rcases query with ((coin | command) | refused)
  · rfl
  · cases command <;> try rfl
    · rename_i handle request
      cases reply with
      | none => rfl
      | some response =>
        funext owner
        by_cases same : owner = .serverPeer response.keyId <;>
          simp [unmap, updateG, RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate,
            RegistrationNativePlatformPublicAdapterLiveFsServerView.buildUpdate,
            RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build, same, Function.comp_def]
    · rename_i index request
      cases reply with
      | none => rfl
      | some response =>
        funext owner
        by_cases same : owner = .beacon index <;>
          simp [unmap, updateG, finishG, RegistrationNativePlatformPublicAdapterLiveFsServerView.clientUpdate,
            RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.finishUpdate, same, Function.comp_def]
  · rfl

private theorem after_source (currentScope : Option Scope) (query : Low.Domain) (reply : Low.Range query) (obs : Obs)
    (opening : RegistrationNativeKemServerState.State n source) (before : ClientState n source KemSK) :
    proj1 (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow currentScope query reply obs opening before) =
      afterLowG lastFixed currentScope query reply obs (sourceView opening) (proj1 before) := by
  have hid : mapSnapshot (Root := RatchetChain) id = id := funext mapSnapshot_id
  have snap := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note_source id currentScope query
    (currentScope.bind (sourceView opening).depth) (roster opening.beacons) (unmap before.roots)
    (before.snapshots.map sourceSnapshot) opening before
    (by rw [hid, List.map_id]) (mapRoots_unmap before.roots) rfl
    (fun scope same => by subst same; rfl)
  rw [hid, List.map_id] at snap
  simp only [proj1, afterLowG, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow, roots_source]
  rw [← snap]
  rfl


set_option backward.isDefEq.respectTransparency false in
/-- The literal source getter and actual callback return the same captured view and projected complete state. -/
theorem lowViewG_source (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
    (scope : Option Scope) (query : Low.Domain) (before : ClientState n source KemSK) :
    Prod.map id proj1 <$> (do
      let opening ← RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient
      let result ← (Spec (n := n) (source := source) (KemSK := KemSK)).query (.inl (.inl (opening.parsedAccepts, query)))
      pure ((result.1, sourceView opening),
        RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow scope query result.1 result.2 opening before)) =
      simulateQ (lower created credential policy) ((lowViewG lastFixed scope query).run (proj1 before)) := by
  simp only [lowViewG, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, simulateQ_pure, map_bind, map_pure, lower, bind_map_left]
  congr 1
  funext opening
  congr 1
  funext result
  simp only [Prod.map_apply, id_eq, after_source]

private theorem update_natural {Root : Type} (f : Root → RatchetChain) (query : Low.Domain) (reply : Low.Range query)
    (lastValue : Option Root) (tokens : Nat → Option Root) (roots : Roots Root) :
    updateG query reply (lastValue.map f) (fun handle => (tokens handle).map f) (mapRoots f roots) =
      mapRoots f (updateG query reply lastValue tokens roots) := by
  rcases query with ((coin | command) | refused)
  · rfl
  · cases command <;> try rfl
    · rename_i handle request
      cases reply with
      | none => rfl
      | some response =>
        funext owner
        by_cases same : owner = .serverPeer response.keyId <;>
          simp [updateG, mapRoots, mapInfo, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build,
            same, Option.map_map, Function.comp_def]
    · rename_i index request
      cases reply with
      | none => rfl
      | some response =>
        funext owner
        by_cases same : owner = .beacon index <;>
          simp [updateG, finishG, mapRoots, mapInfo, same, Option.map_map, Function.comp_def]
  · rfl

private theorem note_natural {Root : Type} (f : Root → RatchetChain) (currentScope : Option Scope) (query : Low.Domain)
    (depth : Option Nat) (entries : Roster) (roots : Roots Root) (snapshots : List (Snapshot Root)) :
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note currentScope query depth entries
        (mapRoots f roots) (snapshots.map (mapSnapshot f)) =
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note currentScope query depth entries
        roots snapshots).map (mapSnapshot f) := by
  cases currentScope with
  | none => rfl
  | some selected =>
    by_cases send : isSend query
    · simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send, mapRoots, mapSnapshot]
      rfl
    · simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send]

private theorem after_natural (f : Handle → RatchetChain) (currentScope : Option Scope) (query : Low.Domain)
    (reply : Low.Range query) (obs : List (Option Handle)) (view : View Handle) (s : StateG Handle source KemSK) :
    afterLowG lastFixed currentScope query reply (toObs f obs) (mapView f view) (projC f s) =
      projC f (afterLowG last currentScope query reply obs view s) := by
  simp only [afterLowG, projC, mapView, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last_source,
    update_natural, note_natural]


set_option backward.isDefEq.respectTransparency false in
/-- Handle realization maps the retained pre-call view and complete state without another query. -/
theorem lowViewG_natural (f : Handle → RatchetChain) (scope : Option Scope) (query : Low.Domain)
    (before : StateG Handle source KemSK) :
    simulateQ (tau f) ((lowViewG lastFixed scope query).run (projC f before)) =
      (fun result => ((result.1.1, mapView f result.1.2), projC f result.2)) <$>
        (lowViewG last scope query).run before := by
  simp only [lowViewG, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, simulateQ_pure, map_bind, map_pure, tau, bind_map_left]
  congr 1
  funext view
  congr 1
  funext result
  simp only [after_natural]

/-- The extra returned view changes no disclosure observation, for any actual stateful Word replies. -/
theorem lowViewG_observations {Root ObsT WordState : Type}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState ProbComp))
    (lastOf : ObsT → Option Root) (scope : Option Scope) (query : Low.Domain)
    (before : StateG Root source KemSK × WordState)
    (result : (Low.Range query × View Root) × (StateG Root source KemSK × WordState))
    (supported : result ∈ support ((stack (A := fun q : Low.Domain => Low.Range q × View Root) (lowViewG lastOf scope) word query).run before)) :
    result.2.1.history.observations = before.1.history.observations := by
  rcases before with ⟨client, privateState⟩
  rw [stack_apply, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  change actual ∈ support ((word .view).run privateState >>= fun view =>
    (word (.low view.1.parsed query)).run view.2 >>= fun low =>
      pure (((low.1.1, view.1), afterLowG lastOf scope query low.1.1 low.1.2 view.1 client), low.2)) at first
  obtain ⟨view, _viewSupport, continuation⟩ := mem_support_bind_peel _ _ first
  obtain ⟨low, _lowSupport, final⟩ := mem_support_bind_peel _ _ continuation
  have same := eq_of_mem_support_pure _ final
  subst actual
  rfl

/-- The retained view also preserves the original completed low-query protection invariant. -/
theorem lowViewG_query_inv {Root ObsT WordState : Type}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT (WordState × Bool) ProbComp))
    (free : ∀ query, NonRead query → ∀ before result,
      result ∈ support ((word query).run before) → result.2.2 = before.2)
    (blocked : RatchetChain → Prop) (lastOf : ObsT → Option Root) (scope : Option Scope) (query : Low.Domain)
    (client : StateG Root source KemSK) (before : WordState × Bool) (prior : ClientInv blocked client before.2)
    (result : (Low.Range query × View Root) × (StateG Root source KemSK × (WordState × Bool)))
    (supported : result ∈ support ((stack (A := fun q : Low.Domain => Low.Range q × View Root) (lowViewG lastOf scope) word query).run (client, before))) :
    ClientInv blocked result.2.1 result.2.2.2 := by
  rw [stack_apply, support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  change actual ∈ support ((word .view).run before >>= fun view =>
    (word (.low view.1.parsed query)).run view.2 >>= fun low =>
      pure (((low.1.1, view.1), afterLowG lastOf scope query low.1.1 low.1.2 view.1 client), low.2)) at first
  obtain ⟨view, viewRun, continuation⟩ := mem_support_bind_peel _ _ first
  obtain ⟨low, lowRun, final⟩ := mem_support_bind_peel _ _ continuation
  have same := eq_of_mem_support_pure _ final
  subst actual
  have viewMark := free .view (by trivial) before view viewRun
  have lowMark := free (.low view.1.parsed query) (by trivial) view.2 low lowRun
  change ClientInv blocked (afterLowG lastOf scope query low.1.1 low.1.2 view.1 client) low.2.2
  rw [lowMark, viewMark]
  exact RegistrationNativePlatformPublicAdapterLiveFsHandleStop.clientInv_extend blocked client _ before.2 prior
    (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.low_extends lastOf scope query low.1.1 low.1.2 view.1 client)

#guard_full_output_values lowViewG includes [afterLowG]
#guard_full_output_values lowViewG_query_inv includes [RegistrationNativePlatformPublicAdapterLiveFsHandleStop.low_extends,
  RegistrationNativePlatformPublicAdapterLiveFsHandleStop.clientInv_extend]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.lowViewG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.lowViewG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.lowG_lowViewG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.lowG_lowViewG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.lowViewG_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.lowViewG_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.lowViewG_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.lowViewG_natural

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.lowViewG_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.lowViewG_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.lowViewG_query_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.lowViewG_query_inv
