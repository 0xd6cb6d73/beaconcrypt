-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterUnifiedStartupEd
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryStartupTargets
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed
/-! Top-down skeleton of the initial-payload left-or-right bound. The two endpoint quantities are the actual winning and eligibility probabilities of the existing centered initial-payload experiment (`InitialPayloadExperiment.guessingGame` and `eligibleGame`, run from the caller's platform state `previous` with `n = B + F` initial-key slots). The theorem `lor_of_hops` derives both directions of the centered bound `W ≤ ½·E + O + Σ_t L(t, true) + ½·Σ_t L(t, false)` and `½·E ≤ W + O + Σ_t L(t, true) + ½·Σ_t L(t, false)` from nine named hop statements, each of which a later work package discharges on the actual source: the origin hop (changed-prekey exception), the target cover, the material hop from the ordinary profile to the opaque hidden game, the slot partition of the hidden game, the per-slot source law, the nonce hop, the CTX hop and the two fairness statements of the ideal components.

Only the intermediate games after the material hop are abstract (`Games`), and only the loss values are abstract (`Losses`); the real games, the per-target events (`InitialPayloadLorPick.targetEvent`), the ordinary profile and the hidden game are the existing source definitions. Inside the skeleton the experiment is compiled to the ordinary profile with the original startup Ed contract (`InitialPayloadGameCompiler.guessing_ordinary`/`eligible_ordinary` with `UnifiedStartupEd.contract`), the experiment bit is averaged (`InitialPayloadBitAverage.success`), each per-bit event is split along the changed-prekey origin event on the common ordinary outcome (`OrdinaryStartupTargets.profile_outcome`), winning is below eligibility on the origin part (`InitialPayloadLorPick.broadEvent_eligibility`), and the per-target telescope (`HybridArithmeticIndexed.bit_slot_target_bound`) and the origin split (`HybridArithmetic.centered_of_split`) assemble the losses with winning weight one, eligibility weight one half and the origin loss once. No hop is discharged here, no cryptographic assumption is made, and no whole-execution or secrecy equality is assumed: every hypothesis is one hop with its own explicit loss or one exact source split. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult publicResult nativeAdversary)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterHybridArithmetic (Close close_of_boolDistance centered_of_split)
/-- A Boolean event on an optional outcome splits along a second event (generic, no source term). -/
private theorem option_split {X : Type} (work : ProbComp (Option X)) (event other : X → Bool) :
    𝒟[(fun result => result.any event) <$> work] {true} =
      𝒟[(fun result => result.any fun value => event value && !other value) <$> work] {true} +
        𝒟[(fun result => result.any fun value => event value && other value) <$> work] {true} := by
  simp only [← prEvent_eq_evalDist_singleton, prEvent_map]
  rw [prEvent_eq_prEvent_and_add_prEvent_and_not _ _ (fun result => (result.any other) = true), add_comm]
  congr 1 <;> apply prEvent_congr <;> intro result <;> cases result <;> simp

/-- Boolean events on an optional outcome are monotone (generic, no source term). -/
private theorem option_mono {X : Type} (work : ProbComp (Option X)) (event other : X → Bool)
    (implies : ∀ value, event value = true → other value = true) :
    𝒟[(fun result => result.any event) <$> work] {true} ≤ 𝒟[(fun result => result.any other) <$> work] {true} := by
  simp only [← prEvent_eq_evalDist_singleton, prEvent_map]
  apply prEvent_mono
  intro result
  cases result with
  | none => simp
  | some value => simpa using implies value

variable {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (identityIndex : Nat) (identifier : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp Spec A)
variable (guess : RegistrationNativeExperiment.Public → A → Bool)
variable (budget : Budget) (previous : P)

local notation "codec" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-- The intermediate games after the material hop, one per experiment bit, target, event and optional slot. `component` is the hidden game restricted to the tracker value `o` (`none` = no selected initial-key demand); `unfiltered` is the slot client with the unfiltered nonce; `checked` is its checked-nonce source game; `ideal` is its random-view endpoint. Later work packages instantiate them. -/
structure Games (A : Type) (budget : Budget) where
  component : Bool → Target budget → (PublicResult A → Bool) → Option (Slot budget) → ProbComp Bool
  unfiltered : Bool → Target budget → (PublicResult A → Bool) → Slot budget → ProbComp Bool
  checked : Bool → Target budget → (PublicResult A → Bool) → Slot budget → ProbComp Bool
  ideal : Bool → Target budget → (PublicResult A → Bool) → Slot budget → ProbComp Bool

/-- The named loss values: origin per bit, material per bit/target/event side, nonce per bit/target/slot (independent of the event side) and CTX per bit/target/slot/event side. -/
structure Losses (budget : Budget) where
  origin : Bool → ℝ≥0∞
  material : Bool → Target budget → Bool → ℝ≥0∞
  nonce : Bool → Target budget → Slot budget → ℝ≥0∞
  ctx : Bool → Target budget → Slot budget → Bool → ℝ≥0∞

/-- The changed-prekey origin loss, averaged over the experiment bit and charged once. -/
noncomputable def originLoss {budget : Budget} (losses : Losses budget) : ℝ≥0∞ := 2⁻¹ * ∑ bit, losses.origin bit

/-- The per-target loss at event side `w` (`true` = winning client, `false` = eligibility client), averaged over the experiment bit. -/
noncomputable def lorLoss {budget : Budget} (losses : Losses budget) (t : Target budget) (w : Bool) : ℝ≥0∞ :=
  2⁻¹ * ∑ bit, (losses.material bit t w + ∑ s, (losses.ctx bit t s w + losses.nonce bit t s))

/-- The actual winning game: the existing centered experiment's guessing game from the caller's platform state. -/
noncomputable def winning : ProbComp Bool :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.guessingGame (n := budget.cap 4 + budget.cap 5) configuration
    identityIndex identifier rng adversary guess).run' previous

/-- The actual eligibility game of the same experiment. -/
noncomputable def eligible : ProbComp Bool :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := budget.cap 4 + budget.cap 5) configuration
    identityIndex identifier rng adversary).run' previous

/-- The existing ordinary root/material profile at a fixed experiment bit, with startup `ensureInit` fixed to `pure true`. -/
noncomputable def ordinary (bit : Bool) (event : PublicResult A → Bool) : ProbComp Bool :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.ordinaryProfile (n := budget.cap 4 + budget.cap 5) configuration
    (pure true) identityIndex identifier bounds bit adversary event).run' previous

/-- The existing opaque hidden material game at target `t` (accept ordinal `t.1`, created owner `t.2`). -/
noncomputable def hidden (bit : Bool) (t : Target budget) (event : PublicResult A → Bool) : ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.hidden setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route source (pure true) identityIndex identifier t.1.val
    configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) bounds bit adversary event budget t.2 previous

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- Every ordinary event probability is read off one common optional ordinary outcome. -/
private theorem ordinary_map (bit : Bool) (event : PublicResult A → Bool) :
    ordinary configuration identityIndex identifier bounds adversary budget previous bit event =
      (fun result => result.any fun observed => event (publicResult observed.1.1)) <$>
        RegistrationNativePlatformOrdinaryStartupTargets.outcome (n := budget.cap 4 + budget.cap 5) setup checks
          RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
          configuration.agreement.representation configuration.keyView configuration.sealFailure
          (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
          configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
          (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
          (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
          source (pure true) identityIndex identifier bounds (nativeAdversary bit adversary) previous := by
  unfold ordinary RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.ordinaryProfile
  rw [StateT.run'_eq, RegistrationNativePlatformOrdinaryStartupTargets.profile_outcome, Functor.map_map]
  congr 1
  funext result
  cases result <;> rfl

local notation "ORD" => ordinary configuration identityIndex identifier bounds adversary budget previous
local notation "HID" => hidden configuration identityIndex identifier bounds adversary budget previous
local notation "EV" => RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) guess budget
local notation "BROAD" => RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.broadEvent setup.source.crypto codec guess
local notation "ORIGIN" => RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.event setup.source.crypto codec

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- An ordinary event mass splits along a second public event on the common outcome. -/
private theorem ordinary_split (bit : Bool) (event other : PublicResult A → Bool) :
    𝒟[ORD bit event] {true} =
      𝒟[ORD bit (fun result => event result && !other result)] {true} +
        𝒟[ORD bit (fun result => event result && other result)] {true} := by
  rw [ordinary_map, ordinary_map, ordinary_map]
  exact option_split _ _ _

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- Ordinary event masses are monotone in the public event. -/
private theorem ordinary_mono (bit : Bool) (event other : PublicResult A → Bool)
    (implies : ∀ result, event result = true → other result = true) :
    𝒟[ORD bit event] {true} ≤ 𝒟[ORD bit other] {true} := by
  rw [ordinary_map, ordinary_map]
  exact option_mono _ _ _ fun observed => implies (publicResult observed.1.1)

include objects in
/-- The actual winning probability is the bit average of the ordinary guessing masses. -/
private theorem winning_mass :
    𝒟[winning configuration identityIndex identifier rng adversary guess budget previous] {true} =
      2⁻¹ * ∑ bit, 𝒟[ORD bit (BROAD true bit)] {true} := by
  have same : winning configuration identityIndex identifier rng adversary guess budget previous =
      RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.sampled (fun bit => ORD bit (BROAD true bit)) := by
    unfold winning
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler.guessing_ordinary (configuration := configuration)
      (identityIndex := identityIndex) (identifier := identifier) (rng := rng) (adversary := adversary) (guess := guess)
      (objects := objects) (ensureInit := pure true)
      (serverEd := RegistrationNativePlatformPublicAdapterUnifiedStartupEd.contract configuration) (bounds := bounds)]
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler.sampled
      RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.sampled ordinary
    simp only [StateT.run'_eq, StateT.run, map_bind]
    rfl
  rw [same, RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.success, Fintype.sum_bool, mul_add, add_comm]

include objects in
/-- The actual eligibility probability is the bit average of the ordinary eligibility masses. -/
private theorem eligible_mass :
    𝒟[eligible configuration identityIndex identifier rng adversary budget previous] {true} =
      2⁻¹ * ∑ bit, 𝒟[ORD bit (BROAD false bit)] {true} := by
  have same : eligible configuration identityIndex identifier rng adversary budget previous =
      RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.sampled (fun bit => ORD bit (BROAD false bit)) := by
    unfold eligible
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler.eligible_ordinary (configuration := configuration)
      (identityIndex := identityIndex) (identifier := identifier) (rng := rng) (adversary := adversary)
      (objects := objects) (ensureInit := pure true)
      (serverEd := RegistrationNativePlatformPublicAdapterUnifiedStartupEd.contract configuration) (bounds := bounds)]
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadGameCompiler.sampled
      RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.sampled ordinary
    simp only [StateT.run'_eq, StateT.run, map_bind]
    rfl
  rw [same, RegistrationNativePlatformPublicAdapterInitialPayloadBitAverage.success, Fintype.sum_bool, mul_add, add_comm]

include objects in
/-- The centered initial-payload bound from the named hops. The real games are the actual experiment; only the post-material intermediate games and the loss values are abstract. Each hypothesis is one hop or one exact source split, to be discharged by its owner work package: `origin` (origin hop), `cover` (picker coverage on actual support), `material` (ordinary profile to opaque hidden game), `partition` and `slotSource` (tracker-slot partition of the hidden game), `nonce` (unfiltered to checked nonce), `ctx` (checked source game to random view), `fairSome` and `fairNone` (fairness of the ideal and no-slot components). -/
theorem lor_of_hops (games : Games A budget) (losses : Losses budget)
    (origin : ∀ bit, 𝒟[ORD bit (fun result => ORIGIN result.selected)] {true} ≤ losses.origin bit)
    (cover : ∀ bit w, 𝒟[ORD bit (fun result => BROAD w bit result && !ORIGIN result.selected)] {true} =
      ∑ t, 𝒟[ORD bit (EV t w bit)] {true})
    (material : ∀ bit t w,
      ENNReal.ofReal ((ORD bit (EV t w bit)).boolDistance (HID bit t (EV t w bit))) ≤ losses.material bit t w)
    (partition : ∀ bit t w, 𝒟[HID bit t (EV t w bit)] {true} = ∑ o, 𝒟[games.component bit t (EV t w bit) o] {true})
    (slotSource : ∀ bit t w s,
      𝒟[games.component bit t (EV t w bit) (some s)] {true} = 𝒟[games.unfiltered bit t (EV t w bit) s] {true})
    (nonce : ∀ bit t w s, Close (𝒟[games.unfiltered bit t (EV t w bit) s] {true})
      (𝒟[games.checked bit t (EV t w bit) s] {true}) (losses.nonce bit t s))
    (ctx : ∀ bit t w s, ENNReal.ofReal ((games.checked bit t (EV t w bit) s).boolDistance
      (games.ideal bit t (EV t w bit) s)) ≤ losses.ctx bit t s w)
    (fairSome : ∀ t s, ∑ bit, 𝒟[games.ideal bit t (EV t true bit) s] {true} =
      2⁻¹ * ∑ bit, 𝒟[games.ideal bit t (EV t false bit) s] {true})
    (fairNone : ∀ t, ∑ bit, 𝒟[games.component bit t (EV t true bit) none] {true} =
      2⁻¹ * ∑ bit, 𝒟[games.component bit t (EV t false bit) none] {true}) :
    (𝒟[winning configuration identityIndex identifier rng adversary guess budget previous] {true} ≤
        2⁻¹ * 𝒟[eligible configuration identityIndex identifier rng adversary budget previous] {true} +
          originLoss losses + (∑ t, lorLoss losses t true) + 2⁻¹ * ∑ t, lorLoss losses t false) ∧
      (2⁻¹ * 𝒟[eligible configuration identityIndex identifier rng adversary budget previous] {true} ≤
        𝒟[winning configuration identityIndex identifier rng adversary guess budget previous] {true} +
          originLoss losses + (∑ t, lorLoss losses t true) + 2⁻¹ * ∑ t, lorLoss losses t false) := by
  have split (w : Bool) : 2⁻¹ * ∑ bit, 𝒟[ORD bit (BROAD w bit)] {true} =
      ∑ t, 2⁻¹ * ∑ bit, 𝒟[ORD bit (EV t w bit)] {true} +
        2⁻¹ * ∑ bit, 𝒟[ORD bit (fun result => BROAD w bit result && ORIGIN result.selected)] {true} := by
    have each (bit : Bool) : 𝒟[ORD bit (BROAD w bit)] {true} = ∑ t, 𝒟[ORD bit (EV t w bit)] {true} +
        𝒟[ORD bit (fun result => BROAD w bit result && ORIGIN result.selected)] {true} := by
      rw [ordinary_split configuration identityIndex identifier bounds adversary budget previous bit (BROAD w bit)
        (fun result => ORIGIN result.selected), cover bit w]
    rw [Finset.sum_congr rfl fun bit _ => each bit, Finset.sum_add_distrib, mul_add, Finset.sum_comm, Finset.mul_sum]
  have winOrigin : 2⁻¹ * ∑ bit, 𝒟[ORD bit (fun result => BROAD true bit result && ORIGIN result.selected)] {true} ≤
      2⁻¹ * ∑ bit, 𝒟[ORD bit (fun result => BROAD false bit result && ORIGIN result.selected)] {true} := by
    refine mul_le_mul le_rfl (Finset.sum_le_sum fun bit _ => ?_) zero_le zero_le
    apply ordinary_mono
    intro result event
    simp only [Bool.and_eq_true] at event ⊢
    exact ⟨RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.broadEvent_eligibility setup.source.crypto codec guess
      true bit result event.1, event.2⟩
  have changed : 2⁻¹ * ∑ bit, 𝒟[ORD bit (fun result => BROAD false bit result && ORIGIN result.selected)] {true} ≤
      originLoss losses := by
    unfold originLoss
    refine mul_le_mul le_rfl (Finset.sum_le_sum fun bit _ => ?_) zero_le zero_le
    refine le_trans ?_ (origin bit)
    apply ordinary_mono
    intro result event
    simp only [Bool.and_eq_true] at event
    exact event.2
  have targets (t : Target budget) :
      (2⁻¹ * ∑ bit, 𝒟[ORD bit (EV t true bit)] {true} ≤
          2⁻¹ * (2⁻¹ * ∑ bit, 𝒟[ORD bit (EV t false bit)] {true}) + lorLoss losses t true + 2⁻¹ * lorLoss losses t false) ∧
        (2⁻¹ * (2⁻¹ * ∑ bit, 𝒟[ORD bit (EV t false bit)] {true}) ≤
          2⁻¹ * ∑ bit, 𝒟[ORD bit (EV t true bit)] {true} + lorLoss losses t true + 2⁻¹ * lorLoss losses t false) := by
    have materialHop (bit w : Bool) : Close (𝒟[ORD bit (EV t w bit)] {true})
        (∑ o, 𝒟[games.component bit t (EV t w bit) o] {true}) (losses.material bit t w) := by
      rw [← partition bit t w]
      exact close_of_boolDistance _ _ _ (material bit t w)
    have slotHop (bit : Bool) (s : Slot budget) (w : Bool) : Close (𝒟[games.component bit t (EV t w bit) (some s)] {true})
        (𝒟[games.ideal bit t (EV t w bit) s] {true}) (losses.ctx bit t s w + losses.nonce bit t s) := by
      rw [slotSource bit t w s]
      exact RegistrationNativePlatformPublicAdapterHybridArithmetic.Close.mono
        (RegistrationNativePlatformPublicAdapterHybridArithmetic.Close.trans (nonce bit t w s)
          (close_of_boolDistance _ _ _ (ctx bit t w s))) (le_of_eq (add_comm _ _))
    exact RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.bit_slot_target_bound
      (fun bit => 𝒟[ORD bit (EV t true bit)] {true}) (fun bit => 𝒟[ORD bit (EV t false bit)] {true})
      (fun bit o => 𝒟[games.component bit t (EV t true bit) o] {true})
      (fun bit o => 𝒟[games.component bit t (EV t false bit) o] {true})
      (fun bit s => 𝒟[games.ideal bit t (EV t true bit) s] {true})
      (fun bit s => 𝒟[games.ideal bit t (EV t false bit) s] {true})
      (fun bit w => losses.material bit t w) (fun bit s w => losses.ctx bit t s w + losses.nonce bit t s)
      (fun bit => materialHop bit true) (fun bit => materialHop bit false)
      (fun bit s => slotHop bit s true) (fun bit s => slotHop bit s false) (fairSome t) (fairNone t)
  exact centered_of_split _ _
    (2⁻¹ * ∑ bit, 𝒟[ORD bit (fun result => BROAD true bit result && ORIGIN result.selected)] {true})
    (2⁻¹ * ∑ bit, 𝒟[ORD bit (fun result => BROAD false bit result && ORIGIN result.selected)] {true})
    (originLoss losses) (fun t => 2⁻¹ * ∑ bit, 𝒟[ORD bit (EV t true bit)] {true})
    (fun t => 2⁻¹ * ∑ bit, 𝒟[ORD bit (EV t false bit)] {true}) (lorLoss losses)
    ((winning_mass configuration objects identityIndex identifier rng bounds adversary guess budget previous).trans (split true))
    ((eligible_mass configuration objects identityIndex identifier rng bounds adversary guess budget previous).trans (split false))
    winOrigin changed targets

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.Games' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.Games

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.Losses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.Losses

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.originLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.originLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.lorLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.lorLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.winning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.winning

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.eligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.hidden

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.lor_of_hops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.lor_of_hops
