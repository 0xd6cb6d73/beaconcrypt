-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCandsRead
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopClientQuery
/-! Initial-payload reads carry the explicit designation transcript through one opaque read decision and the original continuation. Source lowering, realization, immutable client fields, all optional observations and completed-read protection retain that same transcript and reached state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (ClientInv ReadSafe NonRead)
open ratchet (RatchetChain)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type} {n : Nat}

/-- The explicit transcript is supplied to the actual read decision before the unchanged read continuation. -/
noncomputable def readT {Root ObsT : Type} (transcript : List PqxdhDeploymentInterface.Entry)
    (refused : Option Nat) (request : Request) :
    StateT (StateG Root source KemSK) (OracleComp (VSpec Root ObsT source KemSK))
      (Option (Secret source KemSK)) :=
  fun before => (VSpec Root ObsT source KemSK).query (.read transcript request) >>= readK refused request before

/-- The record client is the instance whose explicit transcript is the current inner ledger transcript. -/
theorem readG_readT {Root ObsT : Type} (refused : Option Nat) (request : Request)
    (before : StateG Root source KemSK) :
    (readG (ObsT := ObsT) refused request).run before =
      (readT before.ledger.ledger.transcript refused request).run before := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem source_step (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
    (transcript : List PqxdhDeploymentInterface.Entry) (refused : Option Nat)
    (request : Request) (before : ClientState n source KemSK) (opening : RegistrationNativeKemServerState.State n source) :
    Prod.map id proj1 <$> (if policy transcript opening request then
        (pure (none, { before with flag := true }) : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) _)
      else do
        let reply ← RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer created credential refused request opening
        pure (reply, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead request reply before)) =
      simulateQ (lower created credential policy) (readK refused request (proj1 before)
        (readOf created credential policy transcript request opening)) := by
  by_cases stop : policy transcript opening request
  · simp only [stop, ↓reduceIte, readOf, readK, simulateQ_pure, map_pure]
    rfl
  · simp only [stop, ↓reduceIte, readOf, Bool.false_eq_true]
    cases request
    case beacon index field =>
      cases field
      case kem =>
        simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer, readK, kemOf]
        cases found : opening.beacons[index]? with
        | none => simp [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead, proj1]
        | some owner =>
          by_cases live : RegistrationNativePlatformPublicAdapterLiveFsKemInterface.kemLive owner
          · by_cases same : refused = some owner.kemHandle
            · simp [live, same, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.revealKem,
                RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead, proj1]
            · simp [live, same, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.revealKem,
                RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead, proj1, lower]
          · simp [live, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead, proj1]
      all_goals simp [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer, readK,
        RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead, proj1]
    all_goals simp [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.answer, readK,
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.afterRead, proj1]

set_option backward.isDefEq.respectTransparency false in
/-- Literal source reading uses the supplied transcript for its policy and the same actual opening and optional pool reply. -/
theorem readT_source (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
    (transcript : List PqxdhDeploymentInterface.Entry) (refused : Option Nat)
    (request : Request) (before : ClientState n source KemSK) :
    Prod.map id proj1 <$> (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead created credential
        (fun _ => policy transcript) refused request).run before =
      simulateQ (lower created credential policy) ((readT (ObsT := Obs) transcript refused request).run (proj1 before)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead.clientRead, readT, StateT.run, simulateQ_bind,
    simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, map_bind, lower, bind_map_left]
  congr 1
  funext opening
  exact source_step created credential policy transcript refused request before opening

set_option backward.isDefEq.respectTransparency false in
/-- Realization changes no read transcript or reply, and keeps the complete projected client state. -/
theorem readT_natural (f : Handle → RatchetChain) (transcript : List PqxdhDeploymentInterface.Entry)
    (refused : Option Nat) (request : Request) (before : StateG Handle source KemSK) :
    simulateQ (tau f) ((readT (ObsT := Obs) transcript refused request).run (projC f before)) =
      Prod.map id (projC f) <$> (readT (ObsT := List (Option Handle)) transcript refused request).run before := by
  simp only [readT, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, map_bind, tau]
  congr 1
  funext decided
  cases decided with
  | policy => simp [readK, projC]
  | stopped => simp [readK, projC]
  | value reply => simp [readK, projC]
  | kem handle =>
    cases handle with
    | none => simp [readK, projC]
    | some handle =>
      by_cases same : refused = some handle
      · simp [readK, projC, same]
      · simp [readK, projC, same, tau]

/-- Every raw supported read preserves the ledger, root table and captured snapshots. -/
theorem readT_fields {Root ObsT : Type} (transcript : List PqxdhDeploymentInterface.Entry)
    (refused : Option Nat) (request : Request) (before : StateG Root source KemSK)
    (result : Option (Secret source KemSK) × StateG Root source KemSK)
    (supported : result ∈ support ((readT (ObsT := ObsT) transcript refused request).run before)) :
    result.2.ledger = before.ledger ∧ result.2.roots = before.roots ∧ result.2.snapshots = before.snapshots := by
  obtain ⟨decided, _first, rest⟩ := mem_support_bind_peel _ _ supported
  cases decided with
  | policy => have same := eq_of_mem_support_pure _ rest; subst result; exact ⟨rfl, rfl, rfl⟩
  | stopped => have same := eq_of_mem_support_pure _ rest; subst result; exact ⟨rfl, rfl, rfl⟩
  | value reply => have same := eq_of_mem_support_pure _ rest; subst result; exact ⟨rfl, rfl, rfl⟩
  | kem handle =>
    simp only [readK] at rest
    cases handle with
    | none =>
      simp only [pure_bind, mem_support_pure_iff] at rest
      subst result
      exact ⟨rfl, rfl, rfl⟩
    | some handle =>
      by_cases same : refused = some handle
      · simp only [same, ↓reduceIte, pure_bind, mem_support_pure_iff] at rest
        subst result
        exact ⟨rfl, rfl, rfl⟩
      · simp only [same, ↓reduceIte] at rest
        obtain ⟨reply, _actual, final⟩ := mem_support_bind_peel _ _ rest
        have equal := eq_of_mem_support_pure _ final
        subst result
        exact ⟨rfl, rfl, rfl⟩

/-- One explicit-transcript read records at most one observation, including optional absence. -/
theorem readT_observations {Root ObsT : Type} (transcript : List PqxdhDeploymentInterface.Entry)
    (refused : Option Nat) (request : Request) (before : StateG Root source KemSK)
    (result : Option (Secret source KemSK) × StateG Root source KemSK)
    (supported : result ∈ support ((readT (ObsT := ObsT) transcript refused request).run before)) :
    result.2.history.observations.length ≤ before.history.observations.length + 1 := by
  obtain ⟨decision, _first, rest⟩ := mem_support_bind_peel _ _ supported
  exact RegistrationNativePlatformPublicAdapterLiveFsHandleCands.readK_observations refused request before decision result rest

/-- Stateful Word interpretation restricts possible read replies while retaining its full reached state. -/
theorem readT_word_observations {Root ObsT WordState : Type}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState ProbComp))
    (transcript : List PqxdhDeploymentInterface.Entry) (refused : Option Nat) (request : Request)
    (before : StateG Root source KemSK) (privateState : WordState)
    (result : (Option (Secret source KemSK) × StateG Root source KemSK) × WordState)
    (supported : result ∈ support ((simulateQ word ((readT transcript refused request).run before)).run privateState)) :
    result.1.2.history.observations.length ≤ before.history.observations.length + 1 := by
  apply readT_observations (ObsT := ObsT) transcript refused request before result.1
  apply OracleComp.support_simulateQ_run'_subset word _ privateState
  rw [StateT.run'_eq, support_map]
  exact ⟨result, supported, rfl⟩

/-- Completed explicit-transcript reads close the same marker invariant after their actual continuation. -/
theorem readT_query_inv {Root ObsT WordState : Type}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT (WordState × Bool) ProbComp))
    (free : ∀ query, NonRead query → ∀ before result,
      result ∈ support ((word query).run before) → result.2.2 = before.2)
    (blocked : RatchetChain → Prop)
    (reads : ∀ transcript request before result,
      result ∈ support ((word (.read transcript request)).run before) →
        ReadSafe blocked before.2 result.2.2 result.1)
    (transcript : List PqxdhDeploymentInterface.Entry) (refused : Option Nat) (request : Request)
    (client : StateG Root source KemSK) (before : WordState × Bool)
    (prior : ClientInv blocked client before.2)
    (result : Option (Secret source KemSK) × (StateG Root source KemSK × (WordState × Bool)))
    (supported : result ∈ support ((stack (readT transcript refused) word request).run (client, before))) :
    ClientInv blocked result.2.1 result.2.2.2 := by
  rw [stack_apply, support_map] at supported
  obtain ⟨completed, actual, rfl⟩ := supported
  simp only [readT, StateT.run] at actual
  change completed ∈ support (((word (.read transcript request)).run before) >>= fun decision =>
    (simulateQ word (readK refused request client decision.1)).run decision.2) at actual
  obtain ⟨decision, readRun, continuation⟩ := mem_support_bind_peel _ _ actual
  have returned : completed.1 ∈ support (readK (ObsT := ObsT) refused request client decision.1) := by
    apply OracleComp.support_simulateQ_run'_subset word _ decision.2
    rw [StateT.run'_eq, support_map]
    exact ⟨completed, continuation, rfl⟩
  have sameMark := RegistrationNativePlatformPublicAdapterLiveFsHandleStop.nonread_marker word free
    (readK (ObsT := ObsT) refused request client decision.1)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.readK_nonread refused request client decision.1)
    decision.2 completed continuation
  change ClientInv blocked completed.1.2 completed.2.2
  rw [sameMark]
  exact RegistrationNativePlatformPublicAdapterLiveFsHandleStop.readK_inv blocked refused request client
    before.2 decision.2.2 decision.1 prior (reads transcript request before decision readRun) completed.1 returned

set_option backward.isDefEq.respectTransparency false in
/-- A stopped decision raises the sticky flag without recording a disclosure. -/
theorem readT_stopped_flag {Root ObsT κ : Type} {C : OracleSpec κ}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (OracleComp C))
    (transcript : List PqxdhDeploymentInterface.Entry) (refused : Option Nat) (request : Request)
    (before : StateG Root source KemSK) (stopped : word (.read transcript request) = pure .stopped) :
    simulateQ word ((readT transcript refused request).run before) = pure (none, { before with flag := true }) := by
  simp only [readT, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  change word (.read transcript request) >>= _ = _
  rw [stopped, pure_bind]
  simp [readK]

set_option backward.isDefEq.respectTransparency false in
/-- An answered decision records that exact reply at the original chronological position. -/
theorem readT_value_history {Root ObsT κ : Type} {C : OracleSpec κ}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (OracleComp C))
    (transcript : List PqxdhDeploymentInterface.Entry) (refused : Option Nat) (request : Request)
    (before : StateG Root source KemSK) (reply : Option (Secret source KemSK))
    (answered : word (.read transcript request) = pure (.value reply)) :
    simulateQ word ((readT transcript refused request).run before) =
      pure (reply, { before with history := RegistrationNativePlatformPublicAdapterLiveDisclosure.note request reply before.history }) := by
  simp only [readT, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  change word (.read transcript request) >>= _ = _
  rw [answered, pure_bind]
  simp [readK]

#guard_full_output_values readT includes [readK]
#guard_full_output_values readT excludes [readG]
#guard_full_output_values readT_observations includes [RegistrationNativePlatformPublicAdapterLiveFsHandleCands.readK_observations]
#guard_full_output_values readT_query_inv includes [RegistrationNativePlatformPublicAdapterLiveFsHandleStop.readK_inv,
  RegistrationNativePlatformPublicAdapterLiveFsHandleStop.nonread_marker]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readG_readT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readG_readT

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_natural

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_word_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_word_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_query_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_query_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_stopped_flag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_stopped_flag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_value_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.readT_value_history
