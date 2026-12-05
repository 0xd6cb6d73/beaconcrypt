-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution
/-! Skeleton of the live forward-secrecy record bound (`PublicAdapterForwardSecrecy.record_lor`): the final two-sided centered bound stated from typed hop obligations, before any hop is proved.

The abstract part is pure probability arithmetic. `Telescope Sess D share` collects, for every session coordinate `σ`, a root world `root σ`, the lineage worlds `atDepth σ d k p` (lineage world `k` of direction `d`, in which cells `1..k` of the tested lineage are uniform, restricted to the event "tested depth = p"), their depth-at-least events `above σ d k m`, the CTX-random worlds `ideal σ d p`, the explicit losses `rootLoss`, `lineLoss`, `ctxLoss`, and seven obligations: the root hop from the session share to the root world, the exact depth split of the root world, the exact depth-at-least split of every lineage world, one lineage hop per depth on the depth-at-least event, one CTX hop per depth, and the fairness of every CTX-random world. `Hops Sess D game` adds the session shares and their exact split of the game. `lor_of_hops` derives, from the fields alone, both centered inequalities with winning losses at weight one and eligibility losses at weight one half; the lineage cost is linear in the depth bound through `HybridArithmeticIndexed.lineage_swap`.

The concrete part fixes the target shapes for every later hop. `recordGame` is the actual record experiment in mode P: the root/test-instrumented initialized record profile `LiveDisclosureRootRecordExecution.profile`, which equals the named live-disclosure extension `LiveDisclosureExecution.modeProfile` for every original observer (`profile_source`, restated with the outer-failure-is-false observation convention as `observe_profile`), decided by the live forward-secrecy record event `LiveFsEvents.record` on the concrete private witness `LiveFsWitness.witness`. A refused startup scores false. `shareGame σ` is the same game restricted to witness session `σ`. Because the witness is a function of the private outcome, the record event is the disjoint union of its session restrictions and `record_split` is an exact equality with no residual. `record_lor_of_hops` therefore turns any telescope for the session shares into the final statement with the telescope's total loss. Nothing here assumes a hop: every obligation is a field that a later work package must construct. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton
open RegistrationNativePlatformPublicAdapterHybridArithmetic
open RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session Target WitnessFn depthBound eligibleAt winningAt record)
open PqxdhDeploymentInterface (Budget)

/-! ### Abstract telescope -/

/-- Typed hop obligations for given session shares. All games and losses are fields; each obligation is constructed by a later work package (`rootHop`: KEM-first root route and initial cell; `recordSplit` and `aboveSplit`: depth partition of the lineage worlds; `lineHop`: one lineage hop per depth; `ctxHop`: full-output CTX hop per depth; `fair`: CTX-random fairness). -/
structure Telescope (Sess : Type) [Fintype Sess] (D : ℕ) (share : Sess → Bool → ProbComp Bool) where
  root : Sess → Bool → ProbComp Bool
  atDepth : Sess → Direction → ℕ → ℕ → Bool → ProbComp Bool
  above : Sess → Direction → ℕ → ℕ → Bool → ProbComp Bool
  ideal : Sess → Direction → ℕ → Bool → ProbComp Bool
  rootLoss : Sess → Bool → ℝ≥0∞
  lineLoss : Sess → Direction → ℕ → Bool → ℝ≥0∞
  ctxLoss : Sess → Direction → ℕ → Bool → ℝ≥0∞
  rootHop : ∀ σ w, ENNReal.ofReal ((share σ w).boolDistance (root σ w)) ≤ rootLoss σ w
  recordSplit : ∀ σ w, 𝒟[root σ w] {true} = ∑ d, ∑ p ∈ Finset.range D, 𝒟[atDepth σ d 0 p w] {true}
  aboveSplit : ∀ σ d k m w, m ≤ D →
    𝒟[above σ d k m w] {true} = ∑ p ∈ Finset.Ico m D, 𝒟[atDepth σ d k p w] {true}
  lineHop : ∀ σ d j w, j + 1 < D →
    ENNReal.ofReal ((above σ d j (j + 1) w).boolDistance (above σ d (j + 1) (j + 1) w)) ≤ lineLoss σ d j w
  ctxHop : ∀ σ d p w, p < D →
    ENNReal.ofReal ((atDepth σ d p p w).boolDistance (ideal σ d p w)) ≤ ctxLoss σ d p w
  fair : ∀ σ d p, p < D → 𝒟[ideal σ d p true] {true} = 2⁻¹ * 𝒟[ideal σ d p false] {true}

/-- The full typed hop obligations of a game: session shares with their exact split of the game, and a telescope for each share. Field `atDepth` is the plan's lineage-world field (`at` is a Lean keyword). -/
structure Hops (Sess : Type) [Fintype Sess] (D : ℕ) (game : Bool → ProbComp Bool) where
  share : Sess → Bool → ProbComp Bool
  root : Sess → Bool → ProbComp Bool
  atDepth : Sess → Direction → ℕ → ℕ → Bool → ProbComp Bool
  above : Sess → Direction → ℕ → ℕ → Bool → ProbComp Bool
  ideal : Sess → Direction → ℕ → Bool → ProbComp Bool
  rootLoss : Sess → Bool → ℝ≥0∞
  lineLoss : Sess → Direction → ℕ → Bool → ℝ≥0∞
  ctxLoss : Sess → Direction → ℕ → Bool → ℝ≥0∞
  split : ∀ w, 𝒟[game w] {true} = ∑ σ, 𝒟[share σ w] {true}
  rootHop : ∀ σ w, ENNReal.ofReal ((share σ w).boolDistance (root σ w)) ≤ rootLoss σ w
  recordSplit : ∀ σ w, 𝒟[root σ w] {true} = ∑ d, ∑ p ∈ Finset.range D, 𝒟[atDepth σ d 0 p w] {true}
  aboveSplit : ∀ σ d k m w, m ≤ D →
    𝒟[above σ d k m w] {true} = ∑ p ∈ Finset.Ico m D, 𝒟[atDepth σ d k p w] {true}
  lineHop : ∀ σ d j w, j + 1 < D →
    ENNReal.ofReal ((above σ d j (j + 1) w).boolDistance (above σ d (j + 1) (j + 1) w)) ≤ lineLoss σ d j w
  ctxHop : ∀ σ d p w, p < D →
    ENNReal.ofReal ((atDepth σ d p p w).boolDistance (ideal σ d p w)) ≤ ctxLoss σ d p w
  fair : ∀ σ d p, p < D → 𝒟[ideal σ d p true] {true} = 2⁻¹ * 𝒟[ideal σ d p false] {true}

section abstract
variable {Sess : Type} [Fintype Sess] {D : ℕ}

/-- Loss charged to one session coordinate: one root loss, `D - 1` lineage losses per direction and `D` CTX losses per direction. -/
noncomputable def Hops.sessionLoss {game : Bool → ProbComp Bool} (h : Hops Sess D game) (σ : Sess) (w : Bool) : ℝ≥0∞ :=
  h.rootLoss σ w + (∑ d, ∑ j ∈ Finset.range (D - 1), h.lineLoss σ d j w) +
    ∑ d, ∑ p ∈ Finset.range D, h.ctxLoss σ d p w

/-- Total loss: the session losses summed over all session coordinates. -/
noncomputable def Hops.total {game : Bool → ProbComp Bool} (h : Hops Sess D game) (w : Bool) : ℝ≥0∞ :=
  ∑ σ, h.sessionLoss σ w

/-- A telescope for given shares together with an exact split of a game into those shares. -/
def Telescope.toHops {share : Sess → Bool → ProbComp Bool} {game : Bool → ProbComp Bool}
    (t : Telescope Sess D share) (split : ∀ w, 𝒟[game w] {true} = ∑ σ, 𝒟[share σ w] {true}) : Hops Sess D game :=
  { share := share, root := t.root, atDepth := t.atDepth, above := t.above, ideal := t.ideal,
    rootLoss := t.rootLoss, lineLoss := t.lineLoss, ctxLoss := t.ctxLoss, split := split,
    rootHop := t.rootHop, recordSplit := t.recordSplit, aboveSplit := t.aboveSplit, lineHop := t.lineHop,
    ctxHop := t.ctxHop, fair := t.fair }

/-- Total loss of a telescope, the same expression as `Hops.total`. -/
noncomputable def Telescope.total {share : Sess → Bool → ProbComp Bool} (t : Telescope Sess D share) (w : Bool) :
    ℝ≥0∞ :=
  ∑ σ, (t.rootLoss σ w + (∑ d, ∑ j ∈ Finset.range (D - 1), t.lineLoss σ d j w) +
    ∑ d, ∑ p ∈ Finset.range D, t.ctxLoss σ d p w)

/-- Completing a telescope with a split keeps its total loss. -/
theorem Telescope.toHops_total {share : Sess → Bool → ProbComp Bool} {game : Bool → ProbComp Bool}
    (t : Telescope Sess D share) (split : ∀ w, 𝒟[game w] {true} = ∑ σ, 𝒟[share σ w] {true}) (w : Bool) :
    (t.toHops split).total w = t.total w := rfl

/-- One session: the share mass is within the session loss of the summed CTX-random masses (root hop, depth split, linear lineage swap, CTX hops). -/
private theorem session_close {game : Bool → ProbComp Bool} (h : Hops Sess D game) (σ : Sess) (w : Bool) :
    Close (𝒟[h.share σ w] {true}) (∑ d, ∑ p ∈ Finset.range D, 𝒟[h.ideal σ d p w] {true}) (h.sessionLoss σ w) := by
  have root := close_of_boolDistance _ _ _ (h.rootHop σ w)
  have direction : ∀ d ∈ (Finset.univ : Finset Direction),
      Close (∑ p ∈ Finset.range D, 𝒟[h.atDepth σ d 0 p w] {true})
        (∑ p ∈ Finset.range D, 𝒟[h.ideal σ d p w] {true})
        ((∑ j ∈ Finset.range (D - 1), h.lineLoss σ d j w) + ∑ p ∈ Finset.range D, h.ctxLoss σ d p w) := by
    intro d _
    have swap := lineage_swap (fun k p => h.atDepth σ d k p w) (fun k m => h.above σ d k m w) D
      (fun j => h.lineLoss σ d j w) (fun k m le => h.aboveSplit σ d k m w le)
      (fun j lt => h.lineHop σ d j w lt)
    have ctx := close_sum (Finset.range D) (fun p => 𝒟[h.atDepth σ d p p w] {true})
      (fun p => 𝒟[h.ideal σ d p w] {true}) (fun p => h.ctxLoss σ d p w)
      (fun p member => close_of_boolDistance _ _ _ (h.ctxHop σ d p w (Finset.mem_range.mp member)))
    exact Close.trans ⟨swap.1, swap.2⟩ ctx
  have summed := close_sum Finset.univ _ _ _ direction
  rw [Finset.sum_add_distrib] at summed
  rw [← h.recordSplit σ w] at summed
  have chained := Close.trans root summed
  simpa only [Hops.sessionLoss, add_assoc] using chained

/-- One session: the CTX-random masses are fair. -/
private theorem session_fair {game : Bool → ProbComp Bool} (h : Hops Sess D game) (σ : Sess) :
    ∑ d, ∑ p ∈ Finset.range D, 𝒟[h.ideal σ d p true] {true} =
      2⁻¹ * ∑ d, ∑ p ∈ Finset.range D, 𝒟[h.ideal σ d p false] {true} := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p member => h.fair σ d p (Finset.mem_range.mp member)

/-- The final two-sided centered bound from the hop obligations alone: winning losses at weight one, eligibility losses at weight one half. -/
theorem lor_of_hops {game : Bool → ProbComp Bool} (h : Hops Sess D game) :
    (𝒟[game true] {true} ≤ 2⁻¹ * 𝒟[game false] {true} + h.total true + 2⁻¹ * h.total false) ∧
      (2⁻¹ * 𝒟[game false] {true} ≤ 𝒟[game true] {true} + h.total true + 2⁻¹ * h.total false) :=
  centered_of_components (fun w => 𝒟[game w] {true}) (fun σ w => 𝒟[h.share σ w] {true}) h.sessionLoss h.split
    fun σ => centered_of_close _ _ _ _ _ _ (session_close h σ true) (session_close h σ false) (session_fair h σ)

end abstract

/-! ### Exact splits of a probability over a finite partition -/

/-- If every supported continuation splits exactly into finitely many parts, so does the bind. -/
theorem split_bind {X ι : Type} [Fintype ι] (prior : ProbComp X) (k : X → ProbComp Bool)
    (parts : ι → X → ProbComp Bool)
    (pointwise : ∀ x ∈ support prior, 𝒟[k x] {true} = ∑ i, 𝒟[parts i x] {true}) :
    𝒟[prior >>= k] {true} = ∑ i, 𝒟[prior >>= parts i] {true} := by
  simp only [← prEvent_eq_evalDist_singleton _ true] at pointwise ⊢
  simp only [prEvent_bind_eq_tsum]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun x => ?_
  rw [← Finset.mul_sum]
  by_cases supported : x ∈ support prior
  · rw [pointwise x supported]
  · simp only [prEvent_eq_zero_of_not_mem_support _ supported, zero_mul]

/-- A Boolean event whose indicator is the sum of the part indicators on the support has the summed probability. -/
theorem split_map {X ι : Type} [Fintype ι] (prior : ProbComp X) (event : X → Bool) (part : ι → X → Bool)
    (pointwise : ∀ x ∈ support prior, (if event x then 1 else 0 : ℝ≥0∞) = ∑ i, if part i x then 1 else 0) :
    𝒟[event <$> prior] {true} = ∑ i, 𝒟[part i <$> prior] {true} := by
  have unit : ∀ b : Bool, 𝒟[(pure b : ProbComp Bool)] {true} = if b then 1 else 0 := by
    intro b
    cases b <;> simp
  simp only [map_eq_bind_pure_comp]
  refine split_bind prior _ _ fun x supported => ?_
  simp only [Function.comp_apply, unit]
  exact pointwise x supported

/-! ### Session restriction of the record event -/

section events
variable {source : RegistrationNativeMldsa.Source} {KemSK Value Log : Type} {budget : Budget}
variable (witness : WitnessFn budget source KemSK Value Log)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)

open Classical in
/-- The record event restricted to session coordinate `σ`: winning (or eligibility) for some target of session `σ`. -/
noncomputable def sessionRecord (winning : Bool) (σ : Session budget)
    (value : Value × RegistrationNativeLedger.State) (log : Log)
    (h : RegistrationNativePlatformPublicAdapterLiveDisclosure.History source KemSK) : Bool :=
  decide (∃ τ : Target budget, τ.session = σ ∧
    (if winning then winningAt witness filter guess τ else eligibleAt witness filter τ) value log h = true)

/-- The record event is the disjoint union of its session restrictions: its indicator is the sum of theirs. -/
theorem record_indicator (winning : Bool) (value : Value × RegistrationNativeLedger.State) (log : Log)
    (h : RegistrationNativePlatformPublicAdapterLiveDisclosure.History source KemSK) :
    (if record witness filter guess winning value log h then 1 else 0 : ℝ≥0∞) =
      ∑ σ, if sessionRecord witness filter guess winning σ value log h then 1 else 0 := by
  have pick : ∀ τ, (if winning then winningAt witness filter guess τ else eligibleAt witness filter τ) value log h = true →
      ∃ w, witness value log h = some w ∧ w.target = τ := by
    intro τ hτ
    cases winning
    · exact RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_target witness filter τ value log h hτ
    · exact RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_target witness filter τ value log h
        (RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt_eligibleAt witness filter guess τ value log h hτ)
  rw [RegistrationNativePlatformPublicAdapterLiveFsEvents.record_eq witness filter guess winning value log h]
  rcases hw : witness value log h with _ | w
  · have none : ∀ σ, sessionRecord witness filter guess winning σ value log h = false := by
      intro σ
      unfold sessionRecord
      rw [decide_eq_false_iff_not]
      rintro ⟨τ, -, hτ⟩
      obtain ⟨w, hw', -⟩ := pick τ hτ
      rw [hw] at hw'
      cases hw'
    simp only [none, Bool.false_eq_true, ite_false, Finset.sum_const_zero]
  · have some : ∀ σ, sessionRecord witness filter guess winning σ value log h =
        (decide (w.target.session = σ) &&
          (if winning then winningAt witness filter guess w.target else eligibleAt witness filter w.target) value log h) := by
      intro σ
      unfold sessionRecord
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, Bool.and_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨τ, same, hτ⟩
        obtain ⟨w', hw', rfl⟩ := pick τ hτ
        rw [hw] at hw'
        cases hw'
        exact ⟨same, hτ⟩
      · exact fun ⟨same, hτ⟩ => ⟨w.target, same, hτ⟩
    simp only [some, Bool.and_eq_true, decide_eq_true_iff]
    by_cases e : (if winning then winningAt witness filter guess w.target else eligibleAt witness filter w.target)
        value log h = true <;> simp [e]

end events

/-! ### The record experiment and its session shares -/

section Record
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel (State Spec)

/-- The record decision on a final instrumented outcome: the live forward-secrecy record event on the concrete private witness, the first-phase value with its ledger state, the root/test trace and its read history. -/
noncomputable def recordDecision (budget : Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (winning : Bool) (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (_publication : RegistrationNativeExperiment.Public) (result : Value × State (n := n) configuration created credential) : Bool :=
  record (RegistrationNativePlatformPublicAdapterLiveFsWitness.witness configuration created credential budget) filter guess winning
    (result.1, result.2.1) result.2.2 (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential result.2.2)

/-- The record decision restricted to witness session `σ`. -/
noncomputable def shareDecision (budget : Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (σ : Session budget) (winning : Bool) (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (_publication : RegistrationNativeExperiment.Public) (result : Value × State (n := n) configuration created credential) : Bool :=
  sessionRecord (RegistrationNativePlatformPublicAdapterLiveFsWitness.witness configuration created credential budget) filter guess
    winning σ (result.1, result.2.1) result.2.2
    (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential result.2.2)

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (Spec (source := source) (KemSK := KemSK) .P) Value)
variable (budget : Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)

/-- The game representation is the named live-disclosure extension under the observation convention: for every decision on successful outcomes, `LiveDisclosureExecution.modeProfile` in mode P with outer Rust failure or divergence scored false equals the instrumented record profile deciding on the embedded physical outcome. The instrumented profile used by `recordGame` only adds private root/test data to that same execution. -/
theorem observe_profile (decision : RegistrationNativeExperiment.Public → Value × RegistrationNativeLedger.State →
      RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
        (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.Platform n KemSK R P source) → Bool) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) configuration identityIndex identifier rng
        bounds .P adversary
        (fun publication output => match output.1 with
          | .ok (value, returned) =>
              decision publication value (RegistrationNativePlatformPublicAdapterSourceRuntime.join returned output.2)
          | .fail _ | .div => false) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile (n := n) configuration correct objects ensureInit
        serverEd identityIndex identifier rng bounds .P adversary
        (fun created credential publication result => decision publication (result.1, result.2.1)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.physical configuration created credential result.2)) :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile_source (n := n) configuration correct objects
    ensureInit serverEd identityIndex identifier rng bounds .P adversary _).symm

/-- The live forward-secrecy record game in mode P: winning (`winning = true`) or eligibility (`winning = false`) of the record event on the actual initialized record execution with live reads. -/
noncomputable def recordGame (winning : Bool) : ProbComp Bool :=
  Prod.fst <$> (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile (n := n) configuration correct objects ensureInit
    serverEd identityIndex identifier rng bounds .P adversary
    (recordDecision (n := n) configuration budget filter guess winning)).run previous

/-- The share of session coordinate `σ`: the same game with the event restricted to witness session `σ`. -/
noncomputable def shareGame (σ : Session budget) (winning : Bool) : ProbComp Bool :=
  Prod.fst <$> (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile (n := n) configuration correct objects ensureInit
    serverEd identityIndex identifier rng bounds .P adversary
    (shareDecision (n := n) configuration budget filter guess σ winning)).run previous

/-- Exact profile split: decisions whose indicators add up pointwise give profile probabilities that add up. -/
private theorem profile_split {ι : Type} [Fintype ι]
    (decision : (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) → (credential : RegistrationNativeMldsa.Credential source) →
      RegistrationNativeExperiment.Public → (Value × State (n := n) configuration created credential) → Bool)
    (parts : ι → (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) → (credential : RegistrationNativeMldsa.Credential source) →
      RegistrationNativeExperiment.Public → (Value × State (n := n) configuration created credential) → Bool)
    (pointwise : ∀ created credential publication result,
      (if decision created credential publication result then 1 else 0 : ℝ≥0∞) =
        ∑ i, if parts i created credential publication result then 1 else 0) :
    𝒟[Prod.fst <$> (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile (n := n) configuration correct objects
        ensureInit serverEd identityIndex identifier rng bounds .P adversary decision).run previous] {true} =
      ∑ i, 𝒟[Prod.fst <$> (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile (n := n) configuration correct
        objects ensureInit serverEd identityIndex identifier rng bounds .P adversary (parts i)).run previous] {true} := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile
  simp only [StateT.run, map_bind]
  refine split_bind _ _ _ fun packet _ => ?_
  rcases packet with ⟨⟨⟨constructor, choice⟩, world⟩, possible⟩
  cases choice with
  | none => simp
  | some ready =>
    dsimp only
    simp only [Functor.map_map]
    exact split_map _ _ _ fun result _ => pointwise _ _ _ result

/-- The record game splits exactly into the session shares: the witness is a function of the private outcome, so no residual mass remains. -/
theorem record_split (winning : Bool) :
    𝒟[recordGame (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess
        previous winning] {true} =
      ∑ σ, 𝒟[shareGame (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter
        guess previous σ winning] {true} :=
  profile_split (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds adversary previous
    (recordDecision (n := n) configuration budget filter guess winning)
    (fun σ => shareDecision (n := n) configuration budget filter guess σ winning)
    fun _ _ _ _ => record_indicator _ filter guess winning _ _ _

/-- The final record statement from a telescope for the session shares: both centered inequalities with the telescope's total loss. The split of the game is `record_split`; every remaining obligation is a field of the telescope. -/
theorem record_lor_of_hops (t : Telescope (Session budget) (depthBound budget)
      (shareGame (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess
        previous)) :
    (𝒟[recordGame (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess
        previous true] {true} ≤
      2⁻¹ * 𝒟[recordGame (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter
        guess previous false] {true} + t.total true + 2⁻¹ * t.total false) ∧
    (2⁻¹ * 𝒟[recordGame (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter
        guess previous false] {true} ≤
      𝒟[recordGame (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess
        previous true] {true} + t.total true + 2⁻¹ * t.total false) :=
  lor_of_hops (t.toHops (record_split (n := n) configuration correct objects ensureInit serverEd identityIndex identifier rng bounds adversary
    budget filter guess previous))

end Record

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.Telescope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.Telescope

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.Hops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.Hops

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.Hops.sessionLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.Hops.sessionLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.Hops.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.Hops.total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.Telescope.toHops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.Telescope.toHops

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.Telescope.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.Telescope.total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.Telescope.toHops_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.Telescope.toHops_total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.lor_of_hops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.lor_of_hops

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.split_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.split_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.split_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.split_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.record_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.record_indicator

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordDecision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordDecision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.observe_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.observe_profile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.record_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.record_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.record_lor_of_hops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.record_lor_of_hops
