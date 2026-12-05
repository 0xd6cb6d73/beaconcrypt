-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal
/-! The generic, source-free half of the private root index used by the live forward-secrecy reduction. `freshOrdinal m log` is the number of distinct family coordinates that were queried strictly before the first occurrence of `m` in the chronological root-query log; `fresh_new` and `fresh_stable` show that it is exactly the fresh-query counter of a pinned root oracle, and `fresh_bound` shows that the original root-query cap bounds it. `indexedClient N client` runs a provenance-tagged root client (its second output is the family coordinate of the tested birth root, chosen inside the client by provenance, never by root bytes) under the private `RootLog` observer and turns the tag into an index in `Fin N`. Erasure (`indexed_erase`, `uniform_erase`, `game_erase`) holds for every tagged client; coverage (`indexed_cover`, `uniform_cover`, `game_cover`) holds whenever the client respects the original root-query cap and its tag is a logged coordinate on every winning outcome, where at the uniform-root level only consistent uniform replies need to be considered. Nothing here depends on the protocol source. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh
open PqxdhCorrelatedExtractFamily (Message)
open PqxdhCorrelatedExpand (RootSpec)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal (ordinal)

/-! ### Fresh-query ordinal on the chronological log -/

/-- Distinct coordinates queried strictly before the first occurrence of `m`. -/
noncomputable def freshOrdinal (m : Message) (log : List Message) : Nat :=
  (log.take (ordinal m log)).toFinset.card

theorem not_mem_take_ordinal (m : Message) (log : List Message) : m ∉ log.take (ordinal m log) := by
  intro present
  obtain ⟨j, hj, same⟩ := List.getElem_of_mem present
  have short : j < ordinal m log := by
    rw [List.length_take] at hj
    omega
  have differs := RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.before_ordinal m log j short
  rw [List.getElem_take] at same
  exact differs same

/-- A logged coordinate has a fresh ordinal below the number of distinct logged coordinates. -/
theorem fresh_lt (m : Message) (log : List Message) (present : m ∈ log) :
    freshOrdinal m log < log.toFinset.card := by
  unfold freshOrdinal
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨m, List.mem_toFinset.mpr present, fun inside => not_mem_take_ordinal m log (List.mem_toFinset.mp inside)⟩
  · intro x inside
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp inside))

/-- The original root-query cap bounds the fresh ordinal of every logged coordinate. -/
theorem fresh_bound (m : Message) (log : List Message) (present : m ∈ log) (cap : Nat)
    (bounded : log.length ≤ cap) : freshOrdinal m log < cap :=
  lt_of_lt_of_le (fresh_lt m log present) (le_trans (List.toFinset_card_le log) bounded)

/-- A first query of `m` gets the current number of distinct coordinates (the `pinImpl` counter). -/
theorem fresh_new (m : Message) (past : List Message) (absent : m ∉ past) :
    freshOrdinal m (past ++ [m]) = past.toFinset.card := by
  unfold freshOrdinal
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.fresh_index m past absent]
  simp

/-- Later queries do not change the fresh ordinal of an already logged coordinate. -/
theorem fresh_stable (m : Message) (past future : List Message) (present : m ∈ past) :
    freshOrdinal m (past ++ future) = freshOrdinal m past := by
  unfold freshOrdinal
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.append_stable m past future present]
  have short := RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootOrdinal.in_range m past present
  rw [List.take_append_of_le_length (Nat.le_of_lt short)]

/-- The private index in `Fin N`; `none` only if the coordinate is beyond the cap. -/
noncomputable def finIndex (N : Nat) (m : Message) (log : List Message) : Option (Fin N) :=
  if h : freshOrdinal m log < N then some ⟨freshOrdinal m log, h⟩ else none

theorem finIndex_isSome (N : Nat) (m : Message) (log : List Message) (present : m ∈ log)
    (bounded : log.length ≤ N) : (finIndex N m log).isSome := by
  unfold finIndex
  split
  · rfl
  · exact absurd (fresh_bound m log present N bounded) ‹_›

/-! ### Index-instrumented root client -/

/-- The tagged client under the private chronological root-query observer. -/
noncomputable def logged {α : Type} (client : OracleComp RootSpec α) : OracleComp RootSpec (α × List Message) :=
  (simulateQ RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.handler client).run []

/-- The decision with the private fresh-query index of the provenance tag. -/
noncomputable def indexedClient (N : Nat) (client : OracleComp RootSpec (Bool × Option Message)) :
    OracleComp RootSpec (Bool × Option (Fin N)) :=
  (fun z => (z.1.1, z.1.2.bind fun m => finIndex N m z.2)) <$> logged client

/-- Removing the index and the private log returns the untagged decision client. -/
theorem indexed_erase (N : Nat) (client : OracleComp RootSpec (Bool × Option Message)) :
    Prod.fst <$> indexedClient N client = Prod.fst <$> client := by
  have forget := RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_forget client []
  unfold indexedClient logged
  rw [Functor.map_map]
  calc (fun z : (Bool × Option Message) × List Message => z.1.1) <$>
        (simulateQ RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.handler client).run [] =
      Prod.fst <$> (Prod.fst <$> (simulateQ RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.handler client).run []) := by
        rw [Functor.map_map]
    _ = Prod.fst <$> client := by rw [forget]

/-- Every winning outcome carries an index, if the tag is a logged coordinate on winning outcomes and the cap holds. -/
theorem indexed_cover (N : Nat) (client : OracleComp RootSpec (Bool × Option Message))
    (bounded : (Prod.fst <$> client).IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot N)
    (cover : ∀ z ∈ support (logged client), z.1.1 = true → ∃ m, z.1.2 = some m ∧ m ∈ z.2) :
    ∀ x ∈ support (indexedClient N client), x.1 = true → x.2.isSome := by
  intro x supported winning
  unfold indexedClient at supported
  rw [support_map] at supported
  obtain ⟨z, reached, rfl⟩ := supported
  have cap : client.IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot N :=
    (OracleComp.isQueryBoundP_map_iff _ _ _).mp bounded
  have length := RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_bound client N cap [] z reached
  obtain ⟨m, tagged, present⟩ := cover z reached winning
  simp only [tagged, Option.bind_some]
  exact finIndex_isSome N m z.2 present (by simpa using length)

/-! ### Lift to the uniform-root game -/

/-- The uniform-root run of any root client (`uniformGame` for non-Boolean outputs). -/
noncomputable def uniformRun {α : Type} (client : OracleComp RootSpec α) : ProbComp α :=
  (simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl client).run' ∅

theorem uniform_erase (N : Nat) (client : OracleComp RootSpec (Bool × Option Message)) :
    Prod.fst <$> uniformRun (indexedClient N client) = PqxdhCorrelatedExpandHybrid.uniformGame (Prod.fst <$> client) := by
  unfold uniformRun PqxdhCorrelatedExpandHybrid.uniformGame
  rw [← indexed_erase N client, simulateQ_map]
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- Coverage at the uniform-root level: only consistent uniform replies need to be considered. -/
theorem uniform_cover (N : Nat) (client : OracleComp RootSpec (Bool × Option Message))
    (bounded : (Prod.fst <$> client).IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot N)
    (cover : ∀ z ∈ support (uniformRun (logged client)), z.1.1 = true → ∃ m, z.1.2 = some m ∧ m ∈ z.2) :
    ∀ x ∈ support (uniformRun (indexedClient N client)), x.1 = true → x.2.isSome := by
  intro x supported winning
  have cap : client.IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot N :=
    (OracleComp.isQueryBoundP_map_iff _ _ _).mp bounded
  unfold uniformRun indexedClient at supported
  rw [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨y, reached, rfl⟩ := supported
  have uniformReached : y.1 ∈ support (uniformRun (logged client)) := by
    unfold uniformRun
    rw [StateT.run'_eq, support_map]
    exact ⟨y, reached, rfl⟩
  have structural : y.1 ∈ support (logged client) :=
    OracleComp.support_simulateQ_run'_subset PqxdhCorrelatedExpandHybrid.uniformImpl _ ∅ uniformReached
  have length := RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_bound client N cap [] y.1 structural
  obtain ⟨m, tagged, present⟩ := cover y.1 uniformReached winning
  simp only [tagged, Option.bind_some]
  exact finIndex_isSome N m y.1.2 present (by simpa using length)

/-! ### Startup-averaged assembly (the shape of `LiveFsRootDistance.rootUniform`) -/

variable {Packet : Type}

/-- Startup, then (if ready) the uniform run of the indexed tagged client; `(false, none)` otherwise. -/
noncomputable def indexedGame (N : Nat) (startup : ProbComp Packet)
    (client : Packet → Option (OracleComp RootSpec (Bool × Option Message))) : ProbComp (Bool × Option (Fin N)) := do
  let packet ← startup
  match client packet with
  | none => pure (false, none)
  | some tagged => uniformRun (indexedClient N tagged)

theorem game_erase (N : Nat) (startup : ProbComp Packet)
    (client : Packet → Option (OracleComp RootSpec (Bool × Option Message))) :
    Prod.fst <$> indexedGame N startup client = (do
      let packet ← startup
      match client packet with
      | none => pure false
      | some tagged => PqxdhCorrelatedExpandHybrid.uniformGame (Prod.fst <$> tagged)) := by
  unfold indexedGame
  rw [map_bind]
  apply bind_congr
  intro packet
  cases client packet with
  | none => simp
  | some tagged => exact uniform_erase N tagged

theorem game_cover (N : Nat) (startup : ProbComp Packet)
    (client : Packet → Option (OracleComp RootSpec (Bool × Option Message)))
    (bounded : ∀ packet ∈ support startup, ∀ tagged, client packet = some tagged →
      (Prod.fst <$> tagged).IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot N)
    (cover : ∀ packet ∈ support startup, ∀ tagged, client packet = some tagged →
      ∀ z ∈ support (uniformRun (logged tagged)), z.1.1 = true → ∃ m, z.1.2 = some m ∧ m ∈ z.2) :
    ∀ x ∈ support (indexedGame N startup client), x.1 = true → x.2.isSome := by
  intro x supported winning
  unfold indexedGame at supported
  rw [mem_support_bind_iff] at supported
  obtain ⟨packet, started, reached⟩ := supported
  cases selected : client packet with
  | none =>
    rw [selected] at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    subst reached
    simp at winning
  | some tagged =>
    rw [selected] at reached
    exact uniform_cover N tagged (bounded packet started tagged selected) (cover packet started tagged selected) x reached winning

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.freshOrdinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.freshOrdinal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.not_mem_take_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.not_mem_take_ordinal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.fresh_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.fresh_lt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.fresh_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.fresh_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.fresh_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.fresh_new

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.fresh_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.fresh_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.finIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.finIndex

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.finIndex_isSome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.finIndex_isSome

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.logged' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.indexedClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.indexedClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.indexed_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.indexed_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.indexed_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.indexed_cover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.uniformRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.uniformRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.uniform_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.uniform_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.uniform_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.uniform_cover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.indexedGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.indexedGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.game_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.game_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.game_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.game_cover
