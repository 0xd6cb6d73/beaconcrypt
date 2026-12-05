-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents

/-! The initializer hop of the live forward-secrecy proof for one private root index, stated on the two-lineage handle world `CellService`. The world keeps a hidden uniform root, the two lineage starts and the eager cells of each lineage; a client asks for production at inputs it knows, for the material of lineage cells through opaque handles, and for live reads of lineage chains, which are stopped below a per-direction threshold. The world-side event is the client's own decision together with the check that neither the hidden root nor any lineage chain below the per-direction span is among the client's candidate values.

The `CellService` definitions below are the checked scratch definitions of the 2026-11-20 live-FS compiler re-plan (`Query`, `Spec`, `World`, `halves`, `impl`, `production`, `initial`, `cells`, `event`, `game`), copied unchanged because the promoted world of F-WP21b does not exist yet. In the production world both starts are the halves of the production INIT-label initializer of the hidden root; in the initial world they are independent of it. `init_core` bounds the distance of the two games for every client, every other oracle service, every stop threshold and every event by `initCoreLoss`: the Extract and HMAC-PRF advantages at the INIT label of the constructed decision observer and of the INIT preimage tester, the finite-image term `2^-352` and the root-guessing term `qCand/2^256`. It is an instance of `LiveFsInitialCoreGeneric.core_bound`, using only that the cell service never reads the hidden root. The premises are the functional HKDF contract `SourceFullCorrect` and a candidate-count resource bound; the resource bills of both reductions and of every challenger world are stated at the end. -/

open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (Reply chainAt cellAt sampleCells)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric (reductionObserver)

namespace CellService

/-- Handle-level cell requests of one private root index: production at a client-known address, the material of cell `index` of the hidden lineage of a direction, and a live read of a hidden lineage chain. -/
inductive Query where
  | known (address : JointKdfAddress)
  | step (lineage : Direction) (index : Nat)
  | reveal (lineage : Direction) (index : Nat)

/-- Reply types of the handle-level cell requests. -/
def Spec : OracleSpec Query
  | .known _ => FullOutput
  | .step _ _ => Material
  | .reveal _ _ => Reply

/-- One world: the hidden root, the two lineage starts, and the eager uniform cells of each lineage. -/
structure World where
  root : RootOutput
  start : Direction → RootOutput
  cells : Direction → List FullOutput

/-- Server sends from the first initializer half, Beacon from the second. -/
def halves (init : HmacBlock) : Direction → RootOutput
  | .serverToBeacon => first32 init
  | .beaconToServer => RawCtxSelectedInitialSecond.secondChain init

/-- The cell service of one world: production at known inputs, material of lineage cells, stopped reads below `stop`. -/
noncomputable def impl (source : FixedHkdfSha512NoSaltSource) (world : World) (stop : Direction → Nat) :
    QueryImpl Spec ProbComp
  | .known address => pure (productionStream source.crypto address)
  | .step d i => pure (PqxdhOrderedChainHybrids.material (cellAt source (world.start d) (world.cells d) i))
  | .reveal d i => pure (if i < stop d then .stopped else .value (chainAt source (world.start d) (world.cells d) i))

/-- Production world: hidden uniform root and both starts derived from its production initializer; no eager cell. -/
noncomputable def production (source : FixedHkdfSha512NoSaltSource) : ProbComp World := do
  let root ← $ᵗ RootOutput
  pure ⟨root, halves (PqxdhServerAuthKeySchedule.initializer source root), fun _ => []⟩

/-- After the initializer hop: both halves independent of the root. -/
noncomputable def initial : ProbComp World := do
  let root ← $ᵗ RootOutput
  let first ← $ᵗ RootOutput
  let second ← $ᵗ RootOutput
  pure ⟨root, fun d => match d with | .serverToBeacon => first | .beaconToServer => second, fun _ => []⟩

/-- Lineage world: `k d` eager uniform cells on lineage `d`. -/
noncomputable def cells (k : Direction → Nat) : ProbComp World := do
  let world ← initial
  let server ← sampleCells (k .serverToBeacon)
  let beacon ← sampleCells (k .beaconToServer)
  pure ⟨world.root, world.start, fun d => match d with | .serverToBeacon => server.1 | .beaconToServer => beacon.1⟩

/-- World-side event: the client's own decision and the byte gate on the hidden root and every hidden lineage chain below the per-direction span. -/
noncomputable def event (source : FixedHkdfSha512NoSaltSource) {Result : Type} (world : World) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (result : Result) : Bool :=
  ok result && !decide (world.root ∈ cands result ∨
    ∃ d : Direction, ∃ i < span d result, chainAt source (world.start d) (world.cells d) i ∈ cands result)

/-- The handle game: sample a world, run the client against its cell service and the other oracles, evaluate the world-side event. -/
noncomputable def game (source : FixedHkdfSha512NoSaltSource) {ι : Type} {Other : OracleSpec ι} {Result : Type}
    (sample : ProbComp World) (other : QueryImpl Other ProbComp) (work : OracleComp (Spec + Other) Result)
    (stop : Direction → Nat) (ok : Result → Bool) (span : Direction → Result → Nat) (cands : Result → List RootOutput) :
    ProbComp Bool := do
  let world ← sample
  event source world ok span cands <$> simulateQ (impl source world stop + other) work

end CellService

open CellService

section Core
variable {ι : Type} {Other : OracleSpec ι} {Result : Type}

/-- The two starts as a direction-indexed function. -/
def startOf (first second : RootOutput) : Direction → RootOutput
  | .serverToBeacon => first
  | .beaconToServer => second

/-- The client run seen by the INIT core: the cell service of the world with the given starts and no eager cell (the hidden root is never read by `impl`). -/
noncomputable def observed (source : FixedHkdfSha512NoSaltSource) (other : QueryImpl Other ProbComp)
    (work : OracleComp (Spec + Other) Result) (stop : Direction → Nat) (first second : RootOutput) :
    ProbComp Result :=
  simulateQ (impl source ⟨first, startOf first second, fun _ => []⟩ stop + other) work

/-- The target-free part of the world-side event: the client's decision and the lineage gate, without the root. -/
noncomputable def decision (source : FixedHkdfSha512NoSaltSource) (ok : Result → Bool) (span : Direction → Result → Nat)
    (cands : Result → List RootOutput) (first second : RootOutput) (result : Result) : Bool :=
  ok result && !decide (∃ d : Direction, ∃ i < span d result, chainAt source (startOf first second d) [] i ∈ cands result)

/-- The INIT core loss of the handle game, as an extended real (finite by construction). -/
noncomputable def initCoreLoss (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (other : QueryImpl Other ProbComp) (work : OracleComp (Spec + Other) Result) (stop : Direction → Nat)
    (ok : Result → Bool) (span : Direction → Result → Nat) (cands : Result → List RootOutput) (qCand : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.coreLoss source hmac
    (observed source other work stop) (decision source ok span cands) cands qCand)

/-- The cell service never reads the hidden root. -/
private theorem impl_root (source : FixedHkdfSha512NoSaltSource) (root root' : RootOutput)
    (start : Direction → RootOutput) (lineages : Direction → List FullOutput) (stop : Direction → Nat) :
    impl source ⟨root, start, lineages⟩ stop = impl source ⟨root', start, lineages⟩ stop := by
  funext query
  cases query <;> rfl

private theorem halves_eq (init : HmacBlock) :
    halves init = startOf (first32 init) (RawCtxSelectedInitialSecond.secondChain init) := by
  funext d
  cases d <;> rfl

private theorem initial_start (first second : RootOutput) :
    (fun d : Direction => match d with | .serverToBeacon => first | .beaconToServer => second) =
      startOf first second := by
  funext d
  cases d <;> rfl

/-- The world-side event is the private event of the generic core. -/
private theorem event_split (source : FixedHkdfSha512NoSaltSource) (root first second : RootOutput)
    (ok : Result → Bool) (span : Direction → Result → Nat) (cands : Result → List RootOutput) (result : Result) :
    event source ⟨root, startOf first second, fun _ => []⟩ ok span cands result =
      RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.privateDecision (decision source ok span cands)
        cands first second root result := by
  simp only [event, decision, RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.privateDecision]
  by_cases rootHit : root ∈ cands result <;>
    by_cases chainHit : ∃ d : Direction, ∃ i < span d result, chainAt source (startOf first second d) [] i ∈ cands result <;>
    simp [rootHit, chainHit]

/-- The production handle game is the actual game of the generic INIT core. -/
theorem production_game (source : FixedHkdfSha512NoSaltSource) (other : QueryImpl Other ProbComp)
    (work : OracleComp (Spec + Other) Result) (stop : Direction → Nat) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) :
    game source (production source) other work stop ok span cands =
      RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.actual source (observed source other work stop)
        (decision source ok span cands) cands := by
  simp only [game, production, RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.actual, bind_assoc,
    pure_bind]
  refine bind_congr fun root => ?_
  rw [halves_eq, observed, impl_root source root (first32 (PqxdhServerAuthKeySchedule.initializer source root))]
  exact congrArg (· <$> _) (funext fun result => event_split source root _ _ ok span cands result)

/-- The initial handle game is the independent game of the generic INIT core. -/
theorem initial_game (source : FixedHkdfSha512NoSaltSource) (other : QueryImpl Other ProbComp)
    (work : OracleComp (Spec + Other) Result) (stop : Direction → Nat) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) :
    game source initial other work stop ok span cands =
      RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.independent (observed source other work stop)
        (decision source ok span cands) cands := by
  simp only [game, initial, RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.independent, bind_assoc,
    pure_bind]
  refine bind_congr fun root => bind_congr fun first => bind_congr fun second => ?_
  rw [initial_start, observed, impl_root source root first]
  exact congrArg (· <$> _) (funext fun result => event_split source root _ _ ok span cands result)

/-- Real-valued INIT core of the handle game. -/
theorem init_core_real (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (other : QueryImpl Other ProbComp)
    (work : OracleComp (Spec + Other) Result) (stop : Direction → Nat) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (qCand : Nat)
    (bounded : ∀ world result, result ∈ support (simulateQ (impl source world stop + other) work) →
      (cands result).length ≤ qCand) :
    (game source (production source) other work stop ok span cands).boolDistance
        (game source initial other work stop ok span cands) ≤
      RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.coreLoss source hmac
        (observed source other work stop) (decision source ok span cands) cands qCand := by
  rw [production_game, initial_game]
  exact RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.core_bound source hmac correct _ _ cands qCand
    fun first second result supported => bounded _ result supported

/-- The INIT-domain initializer hop on the hidden root of the handle world, with private root membership. -/
theorem init_core (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (other : QueryImpl Other ProbComp)
    (work : OracleComp (Spec + Other) Result) (stop : Direction → Nat) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (qCand : Nat)
    (bounded : ∀ world result, result ∈ support (simulateQ (impl source world stop + other) work) →
      (cands result).length ≤ qCand) :
    ENNReal.ofReal ((game source (production source) other work stop ok span cands).boolDistance
        (game source initial other work stop ok span cands)) ≤
      initCoreLoss source hmac other work stop ok span cands qCand :=
  ENNReal.ofReal_le_ofReal (init_core_real source hmac correct other work stop ok span cands qCand bounded)

/-- Both constructed reductions of the handle INIT core make at most two HMAC challenge queries and retain the 32 root draws and every client coin; the INIT tester makes at most `qCand` real INIT evaluations. -/
theorem reduction_queries (source : FixedHkdfSha512NoSaltSource) (other : QueryImpl Other ProbComp)
    (work : OracleComp (Spec + Other) Result) (stop : Direction → Nat) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (qWork qCand : Nat)
    (workBound : ∀ world, (simulateQ (impl source world stop + other) work).IsTotalQueryBound qWork)
    (bounded : ∀ world result, result ∈ support (simulateQ (impl source world stop + other) work) →
      (cands result).length ≤ qCand) :
    (∀ forTester,
      let observe := reductionObserver source (observed source other work stop) (decision source ok span cands) cands forTester
      (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32 observe).IsQueryBoundP
          IsHmacChallengeQuery 2 ∧
        (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32 observe).IsQueryBoundP
          PqxdhFullSecretInputKdf.IsHmacUniformQuery (32 + qWork)) ∧
      (∀ context output result, result ∈ support
          (RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.continuation (observed source other work stop)
            context output) →
        (RawCtxFullPreimageTester.evaluate output (cands result)).IsTotalQueryBound qCand) :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.reduction_queries source _ _ cands qWork qCand
    (fun _ _ => workBound _) fun _ _ result supported => bounded _ result supported

/-- Every challenger world of both reductions of the handle INIT core charges the 32 root draws, the Extract key or random HMAC blocks where used, and the full client run. -/
theorem challenger_queries (hmac : HmacSha512) (source : FixedHkdfSha512NoSaltSource)
    (other : QueryImpl Other ProbComp) (work : OracleComp (Spec + Other) Result) (stop : Direction → Nat)
    (ok : Result → Bool) (span : Direction → Result → Nat) (cands : Result → List RootOutput) (qWork : Nat)
    (workBound : ∀ world, (simulateQ (impl source world stop + other) work).IsTotalQueryBound qWork)
    (forTester : Bool) :
    let observe := reductionObserver source (observed source other work stop) (decision source ok span cands) cands forTester
    (extractRealGame hmac PqxdhServerAuthKeySchedule.uniform32
        (fullExtractReduction hmac .initial observe)).IsTotalQueryBound (32 + qWork) ∧
      (extractUniformGame PqxdhServerAuthKeySchedule.uniform32
        (fullExtractReduction hmac .initial observe)).IsTotalQueryBound (32 + (64 + qWork)) ∧
      (hmacPrfRealGame hmac (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32
        observe)).IsTotalQueryBound (64 + (32 + qWork)) ∧
      (hmacPrfRandomGame (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32
        observe)).IsTotalQueryBound (32 + (64 + (64 + qWork))) ∧
      (independentFullGame PqxdhServerAuthKeySchedule.uniform32 observe).IsTotalQueryBound (32 + (76 + qWork)) :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.challenger_queries hmac source _ _ cands qWork
    (fun _ _ => workBound _) forTester

end Core

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Query' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Spec' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Spec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.World' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.World

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.halves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.halves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.impl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.impl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.production

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.cells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.game

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.startOf' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.startOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.observed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.initCoreLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.initCoreLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.production_game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.production_game

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.initial_game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.initial_game

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.init_core_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.init_core_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.init_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.init_core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.reduction_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.reduction_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.challenger_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore.challenger_queries
