-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompat
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtx
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterUnifiedStartupEd

/-!
The forward-secrecy bound for the initial payload of the live-read experiment (`initial_payload_lor`).

The two endpoint games are the actual initialized initial-payload production profile with its hidden bit sampled first. The eligibility game decides the live initial eligibility event (the original pre-Build J, the deterministic KEM-partnered source witness and initial-key freshness); the guessing game additionally asks that the adversary's final guess equals the bit, with the original false default on failure.

The witness is a function of the outcome, so each event is the disjoint union of its restrictions to one target session. The indicator of the event is the sum of the session indicators, and the game probability is exactly the sum over sessions of the per-session games with the uniform bit drawn first (`initial_split`). Each per-session game is then handled by the one-cell root-indexed telescope: one root hop for the session, an exact split over the private root index, one INIT and first-cell hop per root index, the CTX hop at the first Server-to-Beacon cell, and exact fairness of the random CTX endpoint. There is no lineage step. The telescope's session loss is rearranged into `initialTargetLoss`, which keeps the root-indexed shape: one half of the sum over the bit of the root loss plus, for every root index, the cell loss and the CTX loss.

The endpoint is stated at the startup check `pure true` and the unified startup Ed contract of the configuration. The premises are full source correctness, functional decapsulation and the live-read budget of every publication. The platform model `configuration` and the constructor leaves `objects` are data binders that carry their own platform laws as fields, as in the lane-I and record endpoints. The resource version adds exactly the resource-only cost premises of the initial resource certificate. The no-disclosure theorem restates the exact recovery of the original J games under the no-read embedding, the subevent property of the live eligibility event, and the resulting inequality between the live eligibility game and the J game.
-/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session Direction)
open RegistrationNativePlatformPublicAdapterLiveFsInitialEvents (LiveRespects)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton (Telescope lor_of_telescope)
open RegistrationNativePlatformPublicAdapterLiveFsSkeleton (split_bind split_map)
open RegistrationNativePlatformPublicAdapterLiveFsInitialRoot (initialShare initialRootAvg initialRootPartAvg initialCellAvg
  initialRootLossAvg initialCellLossAvg root_hop_avg cell_hop_avg root_split_avg)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtx (initialIdealAvg initialCtxLossAvg ctx_hop_avg)
open RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution (productionProfile sampledProductionProfile)

/-! ### Probability helpers -/

/-- Supported pointwise equality of true masses lifts through a bind. -/
private theorem bind_true {X : Type} (prior : ProbComp X) (left right : X → ProbComp Bool)
    (pointwise : ∀ x ∈ support prior, 𝒟[left x] {true} = 𝒟[right x] {true}) :
    𝒟[prior >>= left] {true} = 𝒟[prior >>= right] {true} := by
  simp only [← prEvent_eq_evalDist_singleton _ true] at pointwise ⊢
  simp only [prEvent_bind_eq_tsum]
  refine tsum_congr fun x => ?_
  by_cases supported : x ∈ support prior
  · rw [pointwise x supported]
  · simp only [prEvent_eq_zero_of_not_mem_support _ supported, zero_mul]

/-- Supported pointwise comparison of true masses lifts through a bind. -/
private theorem bind_le {X : Type} (prior : ProbComp X) (left right : X → ProbComp Bool)
    (pointwise : ∀ x ∈ support prior, 𝒟[left x] {true} ≤ 𝒟[right x] {true}) :
    𝒟[prior >>= left] {true} ≤ 𝒟[prior >>= right] {true} := by
  simp only [← prEvent_eq_evalDist_singleton _ true] at pointwise ⊢
  simp only [prEvent_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases supported : x ∈ support prior
  · gcongr
    exact pointwise x supported
  · simp only [prEvent_eq_zero_of_not_mem_support _ supported, zero_mul, le_refl]

/-- A pointwise implication of Boolean decisions is monotone in the true mass. -/
private theorem map_le {X : Type} (prior : ProbComp X) (left right : X → Bool)
    (implies : ∀ x, left x = true → right x = true) :
    𝒟[left <$> prior] {true} ≤ 𝒟[right <$> prior] {true} := by
  simp only [map_eq_bind_pure_comp]
  refine bind_le prior _ _ fun x _ => ?_
  cases held : left x
  · simp [held]
  · simp [held, implies x held]

/-- The two directions, written out. -/
private theorem direction_sum (f : Direction → ℝ≥0∞) :
    ∑ direction, f direction = f .beaconToServer + f .serverToBeacon := by
  show ∑ direction ∈ {Direction.beaconToServer, Direction.serverToBeacon}, f direction = _
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]

/-! ### Session indicator -/

/-- An event that implies a present witness is the disjoint union over the witness session. -/
private theorem option_indicator {W S : Type} [Fintype S] (session : W → S) (event : Bool) (found : Option W)
    (dec : ∀ s, Decidable (∃ w, found = some w ∧ session w = s))
    (pick : event = true → ∃ w, found = some w) :
    (if event = true then 1 else 0 : ℝ≥0∞) =
      ∑ s, if (event && @decide _ (dec s)) = true then 1 else 0 := by
  classical
  cases event with
  | false => simp
  | true =>
    obtain ⟨w, rfl⟩ := pick rfl
    simp [Finset.sum_ite_eq]

section indicator
variable {n : Nat} {KemSK R P Value : Type} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

/-- Pointwise indicator split (record analogue `record_indicator`): the live initial eligible or winning event is the sum over target sessions of its session restrictions, because the deterministic witness names exactly one session. -/
theorem initial_indicator (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (winning : Bool) (guess : Value → Bool) (bit : Bool)
    (output : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Output n source KemSK R P Value) :
    (if (if winning then RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligibleCorrect crypto wire budget guess bit output
        else RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible crypto wire budget output) = true then 1 else 0 : ℝ≥0∞) =
      ∑ target : Session budget,
        if RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.sourceEvent crypto wire budget target winning guess bit output = true
        then 1 else 0 := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.sourceEvent
  refine option_indicator
    (fun w : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Witness budget => w.session) _ _ _ fun held => ?_
  have eligible : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible crypto wire budget output = true := by
    cases winning
    · simpa only [Bool.false_eq_true, ↓reduceIte] using held
    · simp only [↓reduceIte, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligibleCorrect,
        Bool.and_eq_true] at held
      exact held.1
  obtain ⟨-, w, found, -⟩ :=
    (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible_iff crypto wire budget output).mp eligible
  exact ⟨w, found⟩

end indicator

/-! ### The endpoint games and the exact session split -/

variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
variable (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)

local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

/-- The live initial-payload eligibility game on the actual initialized production profile with the bit sampled first. -/
noncomputable def initialEligibleGame : StateT P ProbComp Bool :=
  sampledProductionProfile (n := n) configuration identityIndex identifier rng adversary
    (fun _ _ output => RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible setup.source canonical budget output)

/-- The live initial-payload guessing game: eligibility together with a correct final guess of the sampled bit. -/
noncomputable def initialGuessingGame : StateT P ProbComp Bool :=
  sampledProductionProfile (n := n) configuration identityIndex identifier rng adversary
    (fun publication bit output => RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligibleCorrect setup.source
      canonical budget (guess publication) bit output)

/-- The guessing game for `winning = true` and the eligibility game for `winning = false`. -/
noncomputable def initialGame (winning : Bool) : StateT P ProbComp Bool :=
  if winning then initialGuessingGame (n := n) configuration identityIndex identifier rng budget adversary guess
  else initialEligibleGame (n := n) configuration identityIndex identifier rng budget adversary

/-- For one bit, a pointwise indicator split of the production decision splits the true mass of the profile exactly. -/
theorem profile_split {ι : Type} [Fintype ι] (bit : Bool)
    (decision : RegistrationNativeExperiment.Public →
      RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Output n source KemSK R P Value → Bool)
    (parts : ι → RegistrationNativeExperiment.Public →
      RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Output n source KemSK R P Value → Bool)
    (pointwise : ∀ publication output, (if decision publication output = true then 1 else 0 : ℝ≥0∞) =
      ∑ i, if parts i publication output = true then 1 else 0) :
    𝒟[Prod.fst <$> (productionProfile (n := n) configuration identityIndex identifier rng bit adversary decision).run previous]
        {true} =
      ∑ i, 𝒟[Prod.fst <$> (productionProfile (n := n) configuration identityIndex identifier rng bit adversary
        (parts i)).run previous] {true} := by
  unfold productionProfile
  simp only [StateT.run, map_bind]
  refine split_bind _ _ _ fun packet _ => ?_
  rcases packet with ⟨⟨⟨constructor, choice⟩, world⟩, possible⟩
  cases choice with
  | none => simp
  | some ready =>
    dsimp only
    simp only [Functor.map_map]
    exact split_map _ _ _ fun output _ => pointwise _ output

/-- Exact session split (F-WP41 `compile` per bit and session): the endpoint game is the sum over target sessions of the per-session games with the uniform bit sampled first. It holds for every startup check and Ed contract. -/
theorem initial_split (ensureInit : StateT Unit ProbComp Bool)
    (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
      setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) :
    ∀ winning, 𝒟[(initialGame (n := n) configuration identityIndex identifier rng budget adversary guess winning).run'
        previous] {true} =
      ∑ target : Session budget, 𝒟[initialShare (n := n) configuration objects ensureInit serverEd identityIndex identifier
        rng previous budget adversary guess target winning] {true} := by
  intro winning
  have game : initialGame (n := n) configuration identityIndex identifier rng budget adversary guess winning =
      sampledProductionProfile (n := n) configuration identityIndex identifier rng adversary
        (fun publication bit output =>
          if winning then RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligibleCorrect setup.source canonical
            budget (guess publication) bit output
          else RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible setup.source canonical budget output) := by
    cases winning <;> rfl
  rw [game]
  unfold sampledProductionProfile
  simp only [StateT.run'_eq, StateT.run, map_bind]
  refine (split_bind _ _ (fun target bit => Prod.fst <$>
      (productionProfile (n := n) configuration identityIndex identifier rng bit adversary
        (fun publication output => RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.sourceEvent setup.source
          canonical budget target winning (guess publication) bit output)).run previous)
      fun bit _ => profile_split (n := n) configuration identityIndex identifier rng previous adversary bit _ _
        fun publication output => initial_indicator setup.source canonical budget winning (guess publication) bit output).trans ?_
  refine Finset.sum_congr rfl fun target _ => ?_
  unfold initialShare
  exact bind_true _ _ _ fun bit _ =>
    RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.compile (n := n) configuration objects ensureInit serverEd
      identityIndex identifier rng previous correct budget target winning guess bit adversary

/-! ### Loss and telescope -/

/-- The root-indexed initial-payload target loss: one half of the sum over the bit of the root loss plus, for every root index, the INIT and first-cell loss and the CTX loss (privacy, alias and nonce). -/
noncomputable def initialTargetLoss (target : Session budget) (winning : Bool) (qRead : Nat) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∑ bit : Bool,
    (RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.initialRootLoss (n := n) configuration identityIndex identifier
        rng previous budget adversary guess target bit winning +
      ∑ index : Fin (budget.accept + budget.finish),
        (RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialCellLoss (n := n) configuration budget adversary guess
            identityIndex identifier rng previous target bit index winning qRead +
          RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialCtxLoss (n := n) configuration adversary guess
            identityIndex identifier rng previous target bit index winning fallback qRead))

/-- The one-cell root-indexed telescope of the initial payload at the endpoint startup check and Ed contract. -/
noncomputable def initialTelescope (full : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (qRead : Nat)
    (bounded : ∀ publication, LiveRespects budget qRead (adversary publication)) :
    Telescope (Session budget) (Fin (budget.accept + budget.finish)) 1
      (fun target winning => initialShare (n := n) configuration objects (pure true)
        (RegistrationNativePlatformPublicAdapterUnifiedStartupEd.contract configuration) identityIndex identifier rng previous
        budget adversary guess target winning) where
  root := fun target winning =>
    initialRootAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess target winning
  rootPart := fun target index winning =>
    initialRootPartAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess target index winning
  initialPart := fun target index winning =>
    initialCellAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess target index winning
  atDepth := fun target index direction _ _ winning =>
    if direction = .serverToBeacon then
      initialCellAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess target index winning
    else pure false
  above := fun target index direction _ lower winning =>
    if lower = 0 then
      (if direction = .serverToBeacon then
        initialCellAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess target index winning
      else pure false)
    else pure false
  ideal := fun target index direction _ winning =>
    if direction = .serverToBeacon then
      initialIdealAvg (n := n) configuration adversary guess identityIndex identifier rng previous target index winning
    else pure false
  rootLoss := fun target winning =>
    initialRootLossAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess target winning
  initialLoss := fun target index winning =>
    initialCellLossAvg (n := n) configuration identityIndex identifier rng previous budget adversary guess target index winning
      qRead
  lineLoss := fun _ _ _ _ _ => 0
  ctxLoss := fun target index direction _ winning =>
    if direction = .serverToBeacon then
      initialCtxLossAvg (n := n) configuration adversary guess identityIndex identifier rng previous target index winning
        fallback qRead
    else 0
  rootHop := fun target winning =>
    root_hop_avg (n := n) configuration objects (pure true)
      (RegistrationNativePlatformPublicAdapterUnifiedStartupEd.contract configuration) identityIndex identifier rng previous
      budget adversary guess full.root functional qRead bounded target winning
  rootSplit := fun target winning =>
    root_split_avg (n := n) configuration objects (pure true)
      (RegistrationNativePlatformPublicAdapterUnifiedStartupEd.contract configuration) identityIndex identifier rng previous
      budget adversary guess qRead bounded target winning
  initialHop := fun target index winning =>
    cell_hop_avg (n := n) configuration objects (pure true)
      (RegistrationNativePlatformPublicAdapterUnifiedStartupEd.contract configuration) identityIndex identifier rng previous
      budget adversary guess full qRead bounded target index winning
  recordSplit := by
    intro target index winning
    simp
  aboveSplit := by
    intro target index direction stage lower winning within
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp within with rfl | rfl
    · simp
    · simp
  lineHop := by
    intro target index direction stage winning within
    omega
  ctxHop := by
    intro target index direction depth winning _
    cases direction
    · simp
    · simpa only [↓reduceIte] using
        ctx_hop_avg (n := n) configuration adversary guess identityIndex identifier rng previous target index winning fallback
          objects (pure true) (RegistrationNativePlatformPublicAdapterUnifiedStartupEd.contract configuration) qRead bounded
  fair := by
    intro target index direction depth _
    cases direction
    · simp
    · simpa only [↓reduceIte] using
        RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.initial_fair (n := n) configuration adversary guess
          identityIndex identifier rng previous target index

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The telescope's session loss is exactly the root-indexed target loss (finite-sum rearrangement). -/
theorem initial_session_loss (full : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (qRead : Nat)
    (bounded : ∀ publication, LiveRespects budget qRead (adversary publication)) (target : Session budget) (winning : Bool) :
    (initialTelescope (n := n) configuration objects identityIndex identifier rng previous budget adversary guess fallback
        full functional qRead bounded).sessionLoss target winning =
      initialTargetLoss (n := n) configuration identityIndex identifier rng previous budget adversary guess fallback target
        winning qRead := by
  simp only [Telescope.sessionLoss, initialTelescope, initialTargetLoss, initialRootLossAvg, initialCellLossAvg,
    initialCtxLossAvg, direction_sum, Nat.sub_self, Finset.range_zero, Finset.sum_const_zero, add_zero,
    Finset.sum_range_one, reduceCtorEq, ↓reduceIte, zero_add, Fintype.sum_bool, Finset.sum_add_distrib, mul_add,
    Finset.mul_sum]
  ring

/-! ### Endpoint theorems -/

include objects in
/-- The initial-payload forward-secrecy bound in the two-sided centered form, at the endpoint startup check and Ed contract. -/
theorem initial_payload_lor (full : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (qRead : Nat)
    (bounded : ∀ publication, LiveRespects budget qRead (adversary publication)) :
    (𝒟[(initialGuessingGame (n := n) configuration identityIndex identifier rng budget adversary guess).run' previous] {true} ≤
        2⁻¹ * 𝒟[(initialEligibleGame (n := n) configuration identityIndex identifier rng budget adversary).run' previous] {true} +
        ∑ target, initialTargetLoss (n := n) configuration identityIndex identifier rng previous budget adversary guess fallback
          target true qRead +
        2⁻¹ * ∑ target, initialTargetLoss (n := n) configuration identityIndex identifier rng previous budget adversary guess
          fallback target false qRead) ∧
    (2⁻¹ * 𝒟[(initialEligibleGame (n := n) configuration identityIndex identifier rng budget adversary).run' previous] {true} ≤
        𝒟[(initialGuessingGame (n := n) configuration identityIndex identifier rng budget adversary guess).run' previous] {true} +
        ∑ target, initialTargetLoss (n := n) configuration identityIndex identifier rng previous budget adversary guess fallback
          target true qRead +
        2⁻¹ * ∑ target, initialTargetLoss (n := n) configuration identityIndex identifier rng previous budget adversary guess
          fallback target false qRead) := by
  have main := lor_of_telescope
    (game := fun winning =>
      (initialGame (n := n) configuration identityIndex identifier rng budget adversary guess winning).run' previous)
    (initialTelescope (n := n) configuration objects identityIndex identifier rng previous budget adversary guess fallback
      full functional qRead bounded)
    (initial_split (n := n) configuration objects identityIndex identifier rng previous budget adversary guess (pure true)
      (RegistrationNativePlatformPublicAdapterUnifiedStartupEd.contract configuration) full.root)
  simp only [Telescope.total, initial_session_loss] at main
  exact main

include objects in
/-- Absolute form of the initial-payload bound (corollary of the pair through `absolute_of_games`). -/
theorem initial_payload_lor_abs (full : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (qRead : Nat)
    (bounded : ∀ publication, LiveRespects budget qRead (adversary publication)) :
    ENNReal.ofReal |(𝒟[(initialGuessingGame (n := n) configuration identityIndex identifier rng budget adversary guess).run'
        previous] {true}).toReal -
      (1 / 2 : ℝ) * (𝒟[(initialEligibleGame (n := n) configuration identityIndex identifier rng budget adversary).run'
        previous] {true}).toReal| ≤
      ∑ target, (initialTargetLoss (n := n) configuration identityIndex identifier rng previous budget adversary guess fallback
          target true qRead +
        2⁻¹ * initialTargetLoss (n := n) configuration identityIndex identifier rng previous budget adversary guess fallback
          target false qRead) := by
  obtain ⟨upper, lower⟩ := initial_payload_lor (n := n) configuration objects identityIndex identifier rng previous budget
    adversary guess fallback full functional qRead bounded
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact RegistrationNativePlatformPublicAdapterHybridArithmetic.absolute_of_games _ _ _
    (by simpa only [add_assoc] using upper) (by simpa only [add_assoc] using lower)

include objects in
/-- The initial-payload bound together with the initial resource certificate; the resource-only cost premises enter only the resource conjunct. -/
theorem initial_payload_lor_with_resources (full : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (qRead : Nat)
    (bounded : ∀ publication, LiveRespects budget qRead (adversary publication))
    (qGenerate : Nat) (generation : source.generate.IsTotalQueryBound qGenerate)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (allocation : ∀ buffer capacity, configuration.allocateJoin buffer capacity = configuration.reserveFrame capacity.val)
    (qSign qKeygen qEncap : Nat)
    (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (registrationBound : ∀ previous, (configuration.reserveRegistration.run previous).IsTotalQueryBound caps.registration)
    (peerBound : ∀ previous, (configuration.reservePeer.run previous).IsTotalQueryBound caps.peer)
    (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
    (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet) :
    ((𝒟[(initialGuessingGame (n := n) configuration identityIndex identifier rng budget adversary guess).run' previous] {true} ≤
        2⁻¹ * 𝒟[(initialEligibleGame (n := n) configuration identityIndex identifier rng budget adversary).run' previous] {true} +
        ∑ target, initialTargetLoss (n := n) configuration identityIndex identifier rng previous budget adversary guess fallback
          target true qRead +
        2⁻¹ * ∑ target, initialTargetLoss (n := n) configuration identityIndex identifier rng previous budget adversary guess
          fallback target false qRead) ∧
      (2⁻¹ * 𝒟[(initialEligibleGame (n := n) configuration identityIndex identifier rng budget adversary).run' previous] {true} ≤
        𝒟[(initialGuessingGame (n := n) configuration identityIndex identifier rng budget adversary guess).run' previous] {true} +
        ∑ target, initialTargetLoss (n := n) configuration identityIndex identifier rng previous budget adversary guess fallback
          target true qRead +
        2⁻¹ * ∑ target, initialTargetLoss (n := n) configuration identityIndex identifier rng previous budget adversary guess
          fallback target false qRead)) ∧
    ∀ (target : Session budget) (winning : Bool),
      RegistrationNativePlatformPublicAdapterLiveFsInitialResources.InitialResources (n := n) configuration adversary guess
        previous identityIndex identifier rng target winning qRead qGenerate qSign qKeygen qEncap caps :=
  ⟨initial_payload_lor (n := n) configuration objects identityIndex identifier rng previous budget adversary guess fallback
      full functional qRead bounded,
    RegistrationNativePlatformPublicAdapterLiveFsInitialResources.initial_resources (n := n) configuration adversary guess
      previous identityIndex identifier rng qGenerate generation caps allocation qSign qKeygen qEncap signing keygenBound
      encapBound functional registrationBound peerBound bytesBound packetsBound qRead bounded⟩

/-- Live eligibility implies original J on every outcome, so the live eligibility game has at most the true mass of the J game on the same live adversary. -/
theorem eligible_le_j :
    𝒟[(initialEligibleGame (n := n) configuration identityIndex identifier rng budget adversary).run' previous] {true} ≤
      𝒟[(RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.jEligibleGame (n := n) configuration identityIndex
        identifier rng adversary).run' previous] {true} := by
  unfold initialEligibleGame RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.jEligibleGame sampledProductionProfile
    productionProfile
  simp only [StateT.run'_eq, StateT.run, map_bind]
  refine bind_le _ _ _ fun bit _ => bind_le _ _ _ fun packet _ => ?_
  rcases packet with ⟨⟨⟨constructor, choice⟩, world⟩, possible⟩
  cases choice with
  | none => exact le_refl _
  | some ready =>
    dsimp only
    simp only [Functor.map_map]
    exact map_le _ _ _ fun output held =>
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.subevent setup.source canonical budget output held

/-- No-disclosure compatibility for the endpoint games: the J games of the live interface recover the original no-read games exactly under the no-read embedding (F-WP40 `no_disclosure`), live eligibility implies original J on every outcome (F-WP40 `subevent`), and hence the live eligibility game is bounded by the J game of the same live adversary. -/
theorem initial_payload_lor_no_disclosure {A : Type}
    (original : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (originalGuess : RegistrationNativeExperiment.Public → A → Bool) :
    (RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.jEligibleGame (n := n) configuration identityIndex identifier rng
        (fun publication => simulateQ
          (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.embed (source := source) (KemSK := KemSK))
          (original publication)) =
      RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := n) configuration
        identityIndex identifier rng original) ∧
    (RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.jGuessingGame (n := n) configuration identityIndex identifier rng
        (fun publication => simulateQ
          (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.embed (source := source) (KemSK := KemSK))
          (original publication)) originalGuess =
      RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.guessingGame (n := n) configuration
        identityIndex identifier rng original originalGuess) ∧
    (∀ output : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Output n source KemSK R P Value,
      RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible setup.source canonical budget output = true →
        RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible setup.source.crypto
          (RegistrationNativeWire.ledgerCodec canonical)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initialPrivate output.2.2.1) = true) ∧
    𝒟[(initialEligibleGame (n := n) configuration identityIndex identifier rng budget adversary).run' previous] {true} ≤
      𝒟[(RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.jEligibleGame (n := n) configuration identityIndex
        identifier rng adversary).run' previous] {true} :=
  ⟨(RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_disclosure (n := n) configuration identityIndex identifier
      rng original originalGuess).1,
    (RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.no_disclosure (n := n) configuration identityIndex identifier
      rng original originalGuess).2,
    fun output held =>
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompat.subevent setup.source canonical budget output held,
    eligible_le_j (n := n) configuration identityIndex identifier rng previous budget adversary⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy

-- dependency guards

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_indicator

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initialEligibleGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initialEligibleGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initialGuessingGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initialGuessingGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initialGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initialGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.profile_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.profile_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initialTargetLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initialTargetLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initialTelescope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initialTelescope

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_session_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_session_loss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor_abs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor_abs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor_with_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor_with_resources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.eligible_le_j' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.eligible_le_j

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor_no_disclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor_no_disclosure
