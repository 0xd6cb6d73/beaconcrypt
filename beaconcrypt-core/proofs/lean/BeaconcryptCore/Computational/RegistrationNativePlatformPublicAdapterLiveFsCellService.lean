-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel

/-! The cell world of one private root index of the live forward-secrecy proof, with direction-indexed opaque handles and a root reveal.

A world keeps the hidden root, the start chains of the two ratchet lineages (Server sends on the first initializer half, Beacon on the second) and the eager uniform cells of each lineage. The world type, its samplers (`production`, `initial`, `cells`) and the world-side event are the promoted definitions of `LiveFsInitialCore.CellService`, reused here without change. A handle client asks the cell service `impl` for production at inputs it knows (`known`), for the material of lineage cell `index` of a direction (`step`), for a live read of a lineage chain (`reveal`), which is stopped below the per-direction threshold `stop`, and for a live read of the hidden root (`revealRoot`), which is answered only when every threshold is zero.

`Handle` names a client-known chain, the hidden root, or chain `k` of the lineage of a direction; `realize` gives its bytes in a world and `ofLib d` embeds the single-lineage handles of `LiveFsCellKernel` into lineage `d`, with `realize_ofLib` relating the two interpretations. The per-query laws are: each lineage answers exactly as `LiveFsLazyLineage.lineageImpl` (`impl_step`, `impl_reveal`), so a material-preserving swap of a parent cell above the stop and the extension by a production cell do not change the service (`impl_swap`, `impl_extend`); the production world `ofRoot root` answers every step and reveal by the all-production lineage of the initializer halves (`production_eval`, `production_chain`); reveals below the stop and the root reveal above stop zero are stopped, and at stop zero every reveal is answered (`reveal_stopped`, `revealRoot_stopped`, `reveal_zero`). `join_lift` is the generic per-query to whole-run lift of the join. The stop-zero and stop-`s` instances and their agreement are in `LiveFsCellServiceStop`, the bridge to the proved initializer hop in `LiveFsCellServiceCore`. -/

open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (Reply chainAt cellAt lineageImpl)

namespace CellService

/-! ### Worlds (promoted definitions of `LiveFsInitialCore`) -/

/-- One world: the hidden root, the two lineage starts and the eager cells of each lineage. -/
abbrev World := RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.World

/-- Server sends from the first initializer half, Beacon from the second. -/
abbrev halves (init : HmacBlock) : Direction → RootOutput :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.halves init

/-- Production world: hidden uniform root and both starts derived from its production initializer; no eager cell. -/
noncomputable abbrev production (source : FixedHkdfSha512NoSaltSource) : ProbComp World :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.production source

/-- After the initializer hop: both halves independent of the root. -/
noncomputable abbrev initial : ProbComp World :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.initial

/-- Lineage world: `k d` eager uniform cells on lineage `d`. -/
noncomputable abbrev cells (k : Direction → Nat) : ProbComp World :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.cells k

/-- World-side event: the client's own decision and the byte gate on the hidden root and every lineage chain below the per-direction span. -/
noncomputable abbrev event (source : FixedHkdfSha512NoSaltSource) {Result : Type} (world : World) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (result : Result) : Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event source world ok span cands result

/-- The production world of a fixed root. -/
noncomputable def ofRoot (source : FixedHkdfSha512NoSaltSource) (root : RootOutput) : World :=
  ⟨root, halves (PqxdhServerAuthKeySchedule.initializer source root), fun _ => []⟩

/-- The production world is the production world of a uniform root. -/
theorem production_ofRoot (source : FixedHkdfSha512NoSaltSource) :
    production source = ofRoot source <$> ($ᵗ RootOutput) := by
  simp only [production, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.production,
    map_eq_bind_pure_comp]
  rfl

/-! ### Cell requests and the cell service -/

/-- Handle-level cell requests: production at a client-known address, the material of lineage cell `index` of a direction, a live read of a lineage chain, and a live read of the hidden root. -/
inductive Query where
  | known (address : JointKdfAddress)
  | step (lineage : Direction) (index : Nat)
  | reveal (lineage : Direction) (index : Nat)
  | revealRoot

/-- Reply types of the cell requests. -/
def Spec : OracleSpec Query
  | .known _ => FullOutput
  | .step _ _ => Material
  | .reveal _ _ => Reply
  | .revealRoot => Reply

/-- The cell service of one world: production at known inputs, material of lineage cells, lineage reads stopped below `stop`, the root read stopped unless every threshold is zero. -/
noncomputable def impl (source : FixedHkdfSha512NoSaltSource) (world : World) (stop : Direction → Nat) :
    QueryImpl Spec ProbComp
  | .known address => pure (productionStream source.crypto address)
  | .step d i => pure (PqxdhOrderedChainHybrids.material (cellAt source (world.start d) (world.cells d) i))
  | .reveal d i => pure (if i < stop d then .stopped else .value (chainAt source (world.start d) (world.cells d) i))
  | .revealRoot => pure (if ∃ d, stop d ≠ 0 then .stopped else .value world.root)

/-- The handle game: sample a world, run the client against its cell service and the other oracles, evaluate the world-side event. -/
noncomputable def game (source : FixedHkdfSha512NoSaltSource) {ι : Type} {Other : OracleSpec ι} {Result : Type}
    (sample : ProbComp World) (other : QueryImpl Other ProbComp) (work : OracleComp (Spec + Other) Result)
    (stop : Direction → Nat) (ok : Result → Bool) (span : Direction → Result → Nat) (cands : Result → List RootOutput) :
    ProbComp Bool := do
  let world ← sample
  event source world ok span cands <$> simulateQ (impl source world stop + other) work

/-! ### Direction-indexed handles -/

/-- A client-known chain, the hidden root, or chain `k` of the lineage of direction `d`. -/
inductive Handle where
  | known : RatchetChain → Handle
  | root : Handle
  | lineage (d : Direction) (k : Nat) : Handle

/-- World-side realization of a handle. -/
noncomputable def realize (source : FixedHkdfSha512NoSaltSource) (world : World) : Handle → RatchetChain
  | .known chain => chain
  | .root => RawCtxFreshChainCut.concreteChain world.root
  | .lineage d k => RawCtxFreshChainCut.concreteChain (chainAt source (world.start d) (world.cells d) k)

/-- The single-lineage handles of `LiveFsCellKernel` as handles of lineage `d`. -/
def ofLib (d : Direction) : RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle → Handle
  | .known chain => .known chain
  | .lineage k => .lineage d k

/-- A single-lineage handle embedded into lineage `d` realizes as the `LiveFsCellKernel` interpretation of lineage `d`. -/
theorem realize_ofLib (source : FixedHkdfSha512NoSaltSource) (world : World) (d : Direction)
    (handle : RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle) :
    realize source world (ofLib d handle) =
      RegistrationNativePlatformPublicAdapterLiveFsCellKernel.interpret source (world.start d) (world.cells d) handle := by
  cases handle <;> rfl

/-! ### Per-query laws -/

section Laws
variable (source : FixedHkdfSha512NoSaltSource)

/-- Replace the eager cells of one lineage. -/
def withCells (world : World) (d : Direction) (lineage : List FullOutput) : World :=
  ⟨world.root, world.start, Function.update world.cells d lineage⟩

/-- A step of lineage `d` is the step of the single-lineage service of `d`. -/
theorem impl_step (world : World) (stop : Direction → Nat) (d : Direction) (i : Nat) :
    impl source world stop (.step d i) = lineageImpl source (world.start d) (world.cells d) (stop d) (.step i) := rfl

/-- A reveal of lineage `d` is the reveal of the single-lineage service of `d`. -/
theorem impl_reveal (world : World) (stop : Direction → Nat) (d : Direction) (i : Nat) :
    impl source world stop (.reveal d i) = lineageImpl source (world.start d) (world.cells d) (stop d) (.reveal i) := rfl

private theorem impl_lineage (world world' : World) (stop : Direction → Nat) (d : Direction)
    (root : world'.root = world.root) (start : world'.start = world.start)
    (other : ∀ e, e ≠ d → world'.cells e = world.cells e)
    (same : lineageImpl source (world.start d) (world.cells d) (stop d) =
      lineageImpl source (world.start d) (world'.cells d) (stop d)) :
    impl source world stop = impl source world' stop := by
  funext query
  cases query with
  | known address => rfl
  | step e i =>
      rw [impl_step, impl_step, start]
      by_cases h : e = d
      · subst h
        exact congrFun same (.step i)
      · rw [other e h]
  | reveal e i =>
      rw [impl_reveal, impl_reveal, start]
      by_cases h : e = d
      · subst h
        exact congrFun same (.reveal i)
      · rw [other e h]
  | revealRoot => simp only [impl, root]

/-- Per-query law (as `LiveFsLazyLineage.impl_swap`): when the parent's next chain on lineage `d` is below the stop of `d`, the cell service does not depend on the parent's chain coordinate. -/
theorem impl_swap (world : World) (d : Direction) (prior : List FullOutput) (p p' c : FullOutput)
    (same : material p = material p') (stop : Direction → Nat) (stopped : prior.length + 1 < stop d)
    (lineage : world.cells d = prior ++ [p, c]) :
    impl source world stop = impl source (withCells world d (prior ++ [p', c])) stop := by
  refine impl_lineage source world (withCells world d (prior ++ [p', c])) stop d rfl rfl ?_ ?_
  · intro e h
    simp only [withCells, Function.update_of_ne h]
  · simp only [withCells, Function.update_self, lineage]
    exact RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.impl_swap source (world.start d) prior p p' c same
      (stop d) stopped

/-- Per-query law (as `LiveFsLazyLineage.impl_extend`): appending the production cell of the next chain of lineage `d` does not change the cell service. -/
theorem impl_extend (world : World) (d : Direction) (stop : Direction → Nat) :
    impl source world stop =
      impl source (withCells world d (world.cells d ++
        [RawCtxFullPreimageTester.production source (chainAt source (world.start d) (world.cells d) (world.cells d).length)]))
        stop := by
  refine impl_lineage source world (withCells world d (world.cells d ++
    [RawCtxFullPreimageTester.production source (chainAt source (world.start d) (world.cells d) (world.cells d).length)]))
    stop d rfl rfl ?_ ?_
  · intro e h
    simp only [withCells, Function.update_of_ne h]
  · simp only [withCells, Function.update_self]
    exact RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.impl_extend source (world.start d) (world.cells d) (stop d)

/-- The production world of root `root` answers every step and reveal by the all-production lineage (no eager cell) started at the initializer half of the direction. -/
theorem production_eval (root : RootOutput) (stop : Direction → Nat) (d : Direction) (i : Nat) :
    impl source (ofRoot source root) stop (.step d i) =
        pure (material (RawCtxFullPreimageTester.production source
          (chainAt source (halves (PqxdhServerAuthKeySchedule.initializer source root) d) [] i))) ∧
      impl source (ofRoot source root) stop (.reveal d i) =
        pure (if i < stop d then .stopped
          else .value (chainAt source (halves (PqxdhServerAuthKeySchedule.initializer source root) d) [] i)) := by
  refine ⟨?_, rfl⟩
  simp only [impl, ofRoot, cellAt, List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]
  rfl

/-- The all-production lineage: each next chain is the next chain of the production cell of the previous one. -/
theorem production_chain (start : RootOutput) (i : Nat) :
    chainAt source start [] (i + 1) = nextChain (RawCtxFullPreimageTester.production source (chainAt source start [] i)) := by
  simp only [chainAt, List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]

/-- Stop law: a lineage reveal below the stop of its direction is stopped. -/
theorem reveal_stopped (world : World) (stop : Direction → Nat) (d : Direction) (k : Nat) (below : k < stop d) :
    impl source world stop (.reveal d k) = pure .stopped := by
  simp [impl, below]

/-- Stop law: the root reveal is stopped as soon as some threshold is positive. -/
theorem revealRoot_stopped (world : World) (stop : Direction → Nat) (positive : ∃ d, stop d ≠ 0) :
    impl source world stop .revealRoot = pure .stopped := by
  simp [impl, positive]

/-- At stop zero every reveal is answered with its exact value. -/
theorem reveal_zero (world : World) (d : Direction) (k : Nat) :
    impl source world (fun _ => 0) (.reveal d k) = pure (.value (chainAt source (world.start d) (world.cells d) k)) ∧
      impl source world (fun _ => 0) .revealRoot = pure (.value world.root) := by
  constructor <;> simp [impl]

end Laws

/-- Generic join lift: if a handle-aware reinterpretation `implH` of a byte-level interpreter `implB`, evaluated through a cell oracle `cellsImpl`, projects per query under an invariant, then every adaptive program projects. -/
theorem join_lift {ι κ : Type} {spec : OracleSpec ι} {cellSpec : OracleSpec κ} {σh σb α : Type}
    (cellsImpl : QueryImpl cellSpec ProbComp)
    (implH : QueryImpl spec (StateT σh (OracleComp cellSpec)))
    (implB : QueryImpl spec (StateT σb ProbComp))
    (inv : σh → Prop) (proj : σh → σb)
    (hinv : ∀ t s, inv s → ∀ y ∈ support (simulateQ cellsImpl ((implH t).run s)), inv y.2)
    (hproj : ∀ t s, inv s →
      Prod.map id proj <$> simulateQ cellsImpl ((implH t).run s) = (implB t).run (proj s))
    (oa : OracleComp spec α) (s : σh) (hs : inv s) :
    Prod.map id proj <$> simulateQ cellsImpl ((simulateQ implH oa).run s) = (simulateQ implB oa).run (proj s) := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' (cellsImpl.mapStateTBase implH) implB inv proj
    hinv hproj oa s hs

end CellService

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.halves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.halves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.production

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.cells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.production_ofRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.production_ofRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Query' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.game

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofLib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofLib

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize_ofLib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize_ofLib

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.withCells' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.withCells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl_reveal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl_reveal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl_swap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl_extend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.production_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.production_eval

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.production_chain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.production_chain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.reveal_stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.reveal_stopped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.revealRoot_stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.revealRoot_stopped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.reveal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.reveal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.join_lift' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.join_lift
