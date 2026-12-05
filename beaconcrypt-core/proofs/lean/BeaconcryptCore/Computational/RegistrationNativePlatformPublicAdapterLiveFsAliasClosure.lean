-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosureCtx
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosureLoss
import BeaconcryptCore.Computational.RegistrationOracleStateSupport

/-! Alias and collision closure of the cell world of the live forward-secrecy proof.

An alias is a request whose bytes coincide with a hidden value although the two have different provenance: a client-known KDF input equal to a hidden lineage chain, two lineage positions or directions with equal chain bytes, or a root at another family coordinate equal to the hidden root. Under the handle design of `LiveFsCellService` no hybrid world keeps a byte-keyed cache shared by known and hidden requests, so aliases cost nothing in the joins and the lineage hops; the only alias terms are the read-candidate terms already inside the hop losses and the CTX material-key term of `LiveFsAliasClosureCtx`.

The module proves this case by case.
- World-zero consistency (`production_consistent`): the private journal `journal`, which records every KDF request of the cell service at its byte address with its complete 76-byte cell and raises a sticky flag on a conflicting repeat, stays consistent with production and never conflicts in the production world of any root, with no uniqueness premise on addresses; `journal_forget` shows it is a pure ghost. `hybrid_conflict` is the positive control: an eager cell that differs from production conflicts with an aliasing known request, which is why no hybrid-world state keeps such a table.
- Known-input aliases (`known_alias_free`, `impl_congr`, `known_alias_real`): in every world a known request is answered by public production, so the service of two worlds agrees as soon as steps and unstopped reads agree, with no condition at known inputs; at world zero an aliasing known request receives the hidden cell itself.
- Equal root bytes at distinct family coordinates (`root_coincidence_free`, `root_bytes_free`): the byte-level lineage of a root held at another coordinate is answered by production in every world and, when its bytes equal the hidden root, by the very cells of the hidden lineage at world zero; above stop zero no reply depends on the hidden root bytes.
- Receiver look-ahead, rollback and re-derivation (`step_rederive`, `beyond_eager`): step replies are stateless functions of the lineage position, and positions beyond the eager range are production.
- Read replies equal to a hidden chain (`lineLoss_read_alias`, `initialLoss_read_alias` in `LiveFsAliasClosureLoss`): the finite-image term `2^-352` and the delayed-guess term `qCand/2^256` are summands of the lineage hop loss and of the initializer core loss.
- Direct reads of a hidden chain below the event depth are stopped (`LiveFsCellService.CellService.reveal_stopped`, `revealRoot_stopped`); their cost is the exact stop normalisation, not a probability term. -/

open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt cellAt)
open RegistrationNativePlatformPublicAdapterLiveFsCellService

/-! ### The private KDF journal -/

/-- Journal state: the first complete cell reached at each byte address and a sticky conflict flag. -/
abbrev State := RawCtxKdfRequestTable.Table × Bool

/-- A first reached address is retained; a repeat with a different cell raises the flag. -/
noncomputable def note (address : JointKdfAddress) (output : FullOutput) (before : State) : State := by
  classical
  exact match before.1 address with
  | none => (before.1.cacheQuery address output, before.2)
  | some previous => (before.1, before.2 || decide (previous ≠ output))

/-- The byte address and complete cell behind a KDF request of the cell service: production at a known address, the ratchet address of the lineage chain and its cell for a step; reads are not KDF requests. -/
noncomputable def kdfEntry (source : FixedHkdfSha512NoSaltSource) (world : CellService.World) :
    CellService.Query → Option (JointKdfAddress × FullOutput)
  | .known address => some (address, productionStream source.crypto address)
  | .step d i => some (RawCtxFirstParentRisk.inputAddress (chainAt source (world.start d) (world.cells d) i),
      cellAt source (world.start d) (world.cells d) i)
  | .reveal _ _ => none
  | .revealRoot => none

private theorem note_fresh (address : JointKdfAddress) (output : FullOutput) (before : State)
    (fresh : before.1 address = none) : note address output before = (before.1.cacheQuery address output, before.2) := by
  unfold note
  simp only [fresh]

private theorem note_repeat (address : JointKdfAddress) (output previous : FullOutput) (before : State)
    (found : before.1 address = some previous) :
    note address output before = (before.1, before.2 || decide (previous ≠ output)) := by
  unfold note
  simp only [found]

private noncomputable def noteEntry : Option (JointKdfAddress × FullOutput) → State → State
  | none => id
  | some entry => note entry.1 entry.2

/-- The journal update of one query: cell-service KDF requests are noted, reads and other oracles leave it unchanged. -/
noncomputable def notes (source : FixedHkdfSha512NoSaltSource) (world : CellService.World) {ι : Type}
    {Other : OracleSpec ι} : (CellService.Spec + Other).Domain → State → State
  | .inl query => noteEntry (kdfEntry source world query)
  | .inr _ => id

/-- The cell service and the other oracles with the private journal recorded alongside every reply. -/
noncomputable def journal (source : FixedHkdfSha512NoSaltSource) (world : CellService.World) (stop : Direction → Nat)
    {ι : Type} {Other : OracleSpec ι} (other : QueryImpl Other ProbComp) :
    QueryImpl (CellService.Spec + Other) (StateT State ProbComp) := fun t =>
  StateT.mk fun before => (fun y => (y, notes source world t before)) <$> (CellService.impl source world stop + other) t

section Journal
variable (source : FixedHkdfSha512NoSaltSource) {ι : Type} {Other : OracleSpec ι}

/-- The journal is a ghost: forgetting it gives the actual run of the cell service. -/
theorem journal_forget (world : CellService.World) (stop : Direction → Nat) (other : QueryImpl Other ProbComp)
    {α : Type} (work : OracleComp (CellService.Spec + Other) α) (before : State) :
    Prod.fst <$> (simulateQ (journal source world stop other) work).run before =
      simulateQ (CellService.impl source world stop + other) work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    simp only [journal, StateT.run_mk, bind_map_left, ih]

/-- A consistent conflict-free journal. -/
def Good (before : State) : Prop :=
  RawCtxKdfRequestTable.Consistent source before.1 ∧ before.2 = false

/-- The empty journal is good. -/
theorem good_empty : Good source (∅, false) :=
  ⟨RawCtxKdfRequestTable.consistent_empty source, rfl⟩

private theorem note_good (address : JointKdfAddress) (before : State) (good : Good source before) :
    Good source (note address (productionStream source.crypto address) before) := by
  classical
  rcases good with ⟨consistent, clear⟩
  unfold note
  cases found : before.1 address with
  | none => exact ⟨RawCtxKdfRequestTable.consistent_record source before.1 consistent address, clear⟩
  | some previous =>
    have same := consistent address previous found
    simp only [same]
    exact ⟨consistent, by simp [clear]⟩

/-- In the production world of every root, every KDF request is noted with the production cell of its byte address. -/
theorem kdfEntry_production (root : RootOutput) (query : CellService.Query) (entry : JointKdfAddress × FullOutput)
    (noted : kdfEntry source (CellService.ofRoot source root) query = some entry) :
    entry.2 = productionStream source.crypto entry.1 := by
  cases query with
  | known address =>
    simp only [kdfEntry, Option.some.injEq] at noted
    subst entry
    rfl
  | step d i =>
    simp only [kdfEntry, Option.some.injEq] at noted
    subst entry
    simp only [CellService.ofRoot, cellAt, List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]
    rfl
  | reveal d i => simp [kdfEntry] at noted
  | revealRoot => simp [kdfEntry] at noted

private theorem query_good (root : RootOutput) (stop : Direction → Nat) (other : QueryImpl Other ProbComp)
    (t : (CellService.Spec + Other).Domain) (before : State) (good : Good source before)
    (result : (CellService.Spec + Other).Range t × State)
    (supported : result ∈ support ((journal source (CellService.ofRoot source root) stop other t).run before)) :
    Good source result.2 := by
  simp only [journal, StateT.run_mk, support_map, Set.mem_image] at supported
  obtain ⟨y, _, rfl⟩ := supported
  cases t with
  | inl query =>
    simp only [notes]
    cases noted : kdfEntry source (CellService.ofRoot source root) query with
    | none => exact good
    | some entry =>
      simp only [noteEntry]
      rw [kdfEntry_production source root query entry noted]
      exact note_good source entry.1 before good
  | inr query => exact good

/-- World-zero consistency without any uniqueness premise: in the production world of every root, for every stop, every other oracle and every adaptive program, every reachable journal stays consistent with production and never flags a conflict, even when known inputs, lineage positions or directions share their bytes. -/
theorem production_consistent (root : RootOutput) (stop : Direction → Nat) (other : QueryImpl Other ProbComp)
    {α : Type} (work : OracleComp (CellService.Spec + Other) α) (before : State) (good : Good source before) :
    ∀ result ∈ support ((simulateQ (journal source (CellService.ofRoot source root) stop other) work).run before),
      Good source result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle (journal source (CellService.ofRoot source root) stop other) (Good source)
    (fun t state ok result called => query_good source root stop other t state ok result called) work before good

/-- Positive control: in a hybrid world whose first eager cell of lineage `d` differs from production, a known request at the lineage start followed by the step of cell 0 raises the conflict flag. -/
theorem hybrid_conflict (world : CellService.World) (d : Direction) (first : FullOutput) (rest : List FullOutput)
    (lineage : world.cells d = first :: rest)
    (distinct : first ≠ RawCtxFullPreimageTester.production source (world.start d)) :
    (notes source world (Other := Other) (.inl (.step d 0))
      (notes source world (Other := Other) (.inl (.known (RawCtxFirstParentRisk.inputAddress (world.start d))))
        (∅, false))).2 = true := by
  classical
  have cell : cellAt source (world.start d) (world.cells d) 0 = first := by
    simp [cellAt, lineage]
  have known : notes source world (Other := Other)
      (.inl (.known (RawCtxFirstParentRisk.inputAddress (world.start d)))) (∅, false) =
      ((∅ : RawCtxKdfRequestTable.Table).cacheQuery (RawCtxFirstParentRisk.inputAddress (world.start d))
        (RawCtxFullPreimageTester.production source (world.start d)), false) :=
    note_fresh (RawCtxFirstParentRisk.inputAddress (world.start d))
      (productionStream source.crypto (RawCtxFirstParentRisk.inputAddress (world.start d))) (∅, false) rfl
  rw [known]
  change (note (RawCtxFirstParentRisk.inputAddress (chainAt source (world.start d) (world.cells d) 0))
    (cellAt source (world.start d) (world.cells d) 0) _).2 = true
  rw [cell, note_repeat _ _ _ _ (QueryCache.cacheQuery_self _ _ _)]
  simpa using fun same => distinct same.symm

end Journal

/-! ### Known-input aliases -/

section Aliases
variable (source : FixedHkdfSha512NoSaltSource)

/-- In every world a known request is answered by public production, identically for every world and stop. -/
theorem known_alias_free (world world' : CellService.World) (stop stop' : Direction → Nat) (address : JointKdfAddress) :
    CellService.impl source world stop (.known address) = pure (productionStream source.crypto address) ∧
      CellService.impl source world stop (.known address) = CellService.impl source world' stop' (.known address) :=
  ⟨rfl, rfl⟩

/-- Two worlds give the same cell service as soon as step materials, unstopped reads and (at stop zero) the root agree; no condition at any known input is needed, so known-input aliases never constrain a hop. -/
theorem impl_congr (world world' : CellService.World) (stop : Direction → Nat)
    (step : ∀ d i, material (cellAt source (world.start d) (world.cells d) i) =
      material (cellAt source (world'.start d) (world'.cells d) i))
    (reveal : ∀ d i, stop d ≤ i →
      chainAt source (world.start d) (world.cells d) i = chainAt source (world'.start d) (world'.cells d) i)
    (root : (∀ d, stop d = 0) → world.root = world'.root) :
    CellService.impl source world stop = CellService.impl source world' stop := by
  funext query
  cases query with
  | known address => rfl
  | step d i => simp only [CellService.impl, step d i]
  | reveal d i =>
    by_cases below : i < stop d
    · simp only [CellService.impl, below, ↓reduceIte]
    · simp only [CellService.impl, below, ↓reduceIte, reveal d i (Nat.le_of_not_lt below)]
  | revealRoot =>
    by_cases positive : ∃ d, stop d ≠ 0
    · simp only [CellService.impl, positive, ↓reduceIte]
    · have zero : ∀ d, stop d = 0 := fun d => by
        by_contra ne
        exact positive ⟨d, ne⟩
      simp only [CellService.impl, positive, ↓reduceIte, root zero]

/-- At world zero a known request that aliases hidden chain `i` of lineage `d` receives the hidden cell itself, whose material is the step reply. -/
theorem known_alias_real (root : RootOutput) (stop : Direction → Nat) (d : Direction) (i : Nat) :
    CellService.impl source (CellService.ofRoot source root) stop (.known (RawCtxFirstParentRisk.inputAddress
        (chainAt source ((CellService.ofRoot source root).start d) ((CellService.ofRoot source root).cells d) i))) =
      pure (cellAt source ((CellService.ofRoot source root).start d) ((CellService.ofRoot source root).cells d) i) ∧
    (material <$> (CellService.impl source (CellService.ofRoot source root) stop (.known (RawCtxFirstParentRisk.inputAddress
        (chainAt source ((CellService.ofRoot source root).start d) ((CellService.ofRoot source root).cells d) i))) :
          ProbComp FullOutput)) =
      (CellService.impl source (CellService.ofRoot source root) stop (.step d i) : ProbComp Material) := by
  have same := kdfEntry_production source root (.step d i) _ rfl
  simp only at same
  constructor
  · simp only [CellService.impl, ← same]
  · simp only [CellService.impl, ← same, map_pure]

/-! ### Equal root bytes at distinct family coordinates -/

/-- The all-production lineage of a root held as bytes at another family coordinate. -/
noncomputable def byteChain (root : RootOutput) (d : Direction) (k : Nat) : RootOutput :=
  chainAt source (CellService.halves (PqxdhServerAuthKeySchedule.initializer source root) d) [] k

/-- A root at another family coordinate is never matched to the hidden root by its bytes: its lineage requests are answered by production in every world, and when its bytes equal the hidden root they are answered at world zero by the very cells of the hidden lineage. -/
theorem root_coincidence_free (world : CellService.World) (stop : Direction → Nat) (root other : RootOutput)
    (d : Direction) (k : Nat) :
    CellService.impl source world stop (.known (RawCtxFirstParentRisk.inputAddress (byteChain source other d k))) =
        pure (RawCtxFullPreimageTester.production source (byteChain source other d k)) ∧
      (other = root →
        byteChain source other d k =
            chainAt source ((CellService.ofRoot source root).start d) ((CellService.ofRoot source root).cells d) k ∧
          (material <$> (CellService.impl source (CellService.ofRoot source root) stop
              (.known (RawCtxFirstParentRisk.inputAddress (byteChain source other d k))) : ProbComp FullOutput)) =
            (CellService.impl source (CellService.ofRoot source root) stop (.step d k) : ProbComp Material)) := by
  refine ⟨rfl, fun equal => ?_⟩
  subst equal
  exact ⟨rfl, (known_alias_real source other stop d k).2⟩

/-- Above stop zero no reply depends on the hidden root bytes, so their coincidence with any other root changes nothing. -/
theorem root_bytes_free (world : CellService.World) (root : RootOutput) (stop : Direction → Nat)
    (positive : ∃ d, stop d ≠ 0) :
    CellService.impl source world stop = CellService.impl source ⟨root, world.start, world.cells⟩ stop :=
  impl_congr source world ⟨root, world.start, world.cells⟩ stop (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun zero => absurd positive (by simp [zero]))

/-! ### Look-ahead, rollback and re-derivation -/

/-- A repeated step of the same lineage position (look-ahead, rollback, retry) receives the same reply. -/
theorem step_rederive (world : CellService.World) (stop : Direction → Nat) (d : Direction) (i : Nat) :
    (do
      let first ← (CellService.impl source world stop (.step d i) : ProbComp Material)
      let again ← (CellService.impl source world stop (.step d i) : ProbComp Material)
      pure (first, again) : ProbComp (Material × Material)) =
      pure (material (cellAt source (world.start d) (world.cells d) i),
        material (cellAt source (world.start d) (world.cells d) i)) := by
  simp [CellService.impl]

/-- Positions beyond the eager range of a lineage are production in every world. -/
theorem beyond_eager (world : CellService.World) (stop : Direction → Nat) (d : Direction) (i : Nat)
    (beyond : (world.cells d).length ≤ i) :
    CellService.impl source world stop (.step d i) =
      pure (material (RawCtxFullPreimageTester.production source (chainAt source (world.start d) (world.cells d) i))) := by
  simp only [CellService.impl, cellAt, List.getD_eq_default _ _ beyond]

end Aliases

#guard_full_output_values production_consistent includes [query_good, kdfEntry_production,
  RawCtxKdfRequestTable.consistent_record, PqxdhRecordLiftFlat.support_keep_oracle]
#guard_full_output_values root_coincidence_free includes [known_alias_real, kdfEntry_production]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.State' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.State

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.note' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.note

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.kdfEntry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.kdfEntry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.notes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.notes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.journal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.journal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.journal_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.journal_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.Good' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.Good

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.good_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.good_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.kdfEntry_production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.kdfEntry_production

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.production_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.production_consistent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.hybrid_conflict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.hybrid_conflict

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.known_alias_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.known_alias_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.impl_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.impl_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.known_alias_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.known_alias_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.byteChain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.byteChain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.root_coincidence_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.root_coincidence_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.root_bytes_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.root_bytes_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.step_rederive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.step_rederive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.beyond_eager' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.beyond_eager
