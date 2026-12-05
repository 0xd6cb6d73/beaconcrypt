-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix
/-! Key stage of the archival later-disclosure middle hop.

The archival indexed uniform-root game `ArchivalIndexedGame.uniformGame` samples the actual startup and then runs the uniform-root observation, in which every fresh 32-byte registration root is uniform and the 108-byte key-schedule output of the production schedule is derived from it. This module replaces every such derived entry by 108 uniform bytes. `entryGame` samples the same startup, keeps the same refusal branch, and runs the root-free entry client `LaterDisclosureEntryFactor.entryClient` against VCVio's lazy uniform table of 108-byte entries (`RootDerivationHybrid.uniform`).

For one supported startup sample, `initial_key_hop` composes three checked facts: the uniform-root observation has the distribution of the real root-derivation game on the entry client (`LaterDisclosureEntryFactor.entry_factor`, transported by `PqxdhServerAuthKeySchedule.advantage_congr`); under the original public budget the entry client makes at most A+F entry requests (`entry_bounded`); and the root-derivation hybrid costs the four key-schedule advantages of `PqxdhRegistrationJointKemSecondEntry.keyScheduleBound` per request (`RootDerivationHybrid.keySchedule_bound`, from the existing `SourceFullCorrect`). `keyScheduleBound` already contains both Extract-uniform and both HMAC-SHA-512 PRF terms of the schedule (the initial-label and the message-label step), so no extra factor and no cross-label assumption appears. `key_hop` averages the per-startup bound over the shared startup sample by `HybridArithmetic.distance_of_average`; the loss `loss` is the startup expectation of the per-startup sum `initialLoss`, with zero on the refusal branch. `initialLoss_le`, `loss_le` and `loss_ne_top` show that the loss is finite: every Boolean advantage is at most one, so the loss is at most four times A+F.

`lorLoss`/`lorEntryGame`/`lor_key_hop` and `appLoss`/`appEntryGame`/`app_key_hop` instantiate the generic statements at the LR and APP target views, so that the left game is literally the intermediate game `LaterDisclosurePrefix.mid` respectively `appMid` of the prefix hop. No cryptographic assumption beyond the existing key-schedule advantages is used, and no hop is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhServerAuthKeySchedule (Output fromRoot)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)

private theorem boolDistance_le_one (p q : ProbComp Bool) : p.boolDistance q ≤ 1 := by
  unfold ProbComp.boolDistance
  have left := ENNReal.toReal_mono ENNReal.one_ne_top (evalDist_apply_le_one p {true})
  have right := ENNReal.toReal_mono ENNReal.one_ne_top (evalDist_apply_le_one q {true})
  rw [ENNReal.toReal_one] at left right
  have leftNonneg : 0 ≤ (𝒟[p] {true}).toReal := ENNReal.toReal_nonneg
  have rightNonneg : 0 ≤ (𝒟[q] {true}).toReal := ENNReal.toReal_nonneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem keyScheduleBound_le_four (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (distinguisher : PqxdhServerAuthKeySchedule.Distinguisher) :
    PqxdhRegistrationJointKemSecondEntry.keyScheduleBound source hmac distinguisher ≤ 4 := by
  unfold PqxdhRegistrationJointKemSecondEntry.keyScheduleBound
  have first := boolDistance_le_one
    (PqxdhSecretInputKdf.extractRealGame hmac PqxdhServerAuthKeySchedule.uniform32
      (PqxdhServerAuthKeySchedule.initExtractReduction source hmac distinguisher))
    (PqxdhSecretInputKdf.extractUniformGame PqxdhServerAuthKeySchedule.uniform32
      (PqxdhServerAuthKeySchedule.initExtractReduction source hmac distinguisher))
  have second := boolDistance_le_one
    (PqxdhSecretInputKdf.hmacPrfRealGame hmac (PqxdhServerAuthKeySchedule.initExpandReduction source distinguisher))
    (PqxdhSecretInputKdf.hmacPrfRandomGame (PqxdhServerAuthKeySchedule.initExpandReduction source distinguisher))
  have third := boolDistance_le_one
    (PqxdhSecretInputKdf.extractRealGame hmac PqxdhServerAuthKeySchedule.uniform32
      (PqxdhServerAuthKeySchedule.stepExtractReduction hmac distinguisher))
    (PqxdhSecretInputKdf.extractUniformGame PqxdhServerAuthKeySchedule.uniform32
      (PqxdhServerAuthKeySchedule.stepExtractReduction hmac distinguisher))
  have fourth := boolDistance_le_one
    (PqxdhSecretInputKdf.hmacPrfRealGame hmac (PqxdhServerAuthKeySchedule.stepExpandReduction distinguisher))
    (PqxdhSecretInputKdf.hmacPrfRandomGame (PqxdhServerAuthKeySchedule.stepExpandReduction distinguisher))
  linarith

section Generic
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable {Value Out : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (decision : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Out → Bool)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (identifier : U64)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)

/-- The key-stage loss of one startup sample: the four key-schedule advantages of each of the A+F constructed per-entry reductions of the root-free entry client. -/
noncomputable def initialLoss (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : ℝ≥0∞ :=
  ∑ index ∈ Finset.range (budget.accept + budget.finish),
    ENNReal.ofReal (PqxdhRegistrationJointKemSecondEntry.keyScheduleBound setup.source setup.hmac
      (RegistrationNativePlatformPublicAdapterRootDerivationHybrid.reduction (fromRoot setup.source)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient configuration bounds mode first
          (RegistrationNativePlatformPublicAdapterArchivalIndexedGame.after second decision) budget previous
          initial selectedAccept selected) index))

/-- The entry game: the same actual startup sample and refusal branch as the indexed uniform-root game, followed by the root-free entry client against the lazy uniform table of 108-byte entries. -/
noncomputable def entryGame (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : ProbComp Bool := do
  let sampled ← RegistrationNativeExperiment.start (n := n) setup source ensureInit identityIndex identifier
  match sampled with
  | none => pure false
  | some initial =>
    RegistrationNativePlatformPublicAdapterRootDerivationHybrid.uniform
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient configuration bounds mode first
        (RegistrationNativePlatformPublicAdapterArchivalIndexedGame.after second decision) budget previous
        initial selectedAccept selected)

/-- The key-stage loss: the startup expectation of `initialLoss`, with zero on the refusal branch. -/
noncomputable def loss (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : ℝ≥0∞ :=
  ∑' sampled : Option (RegistrationNativeExperiment.Initial n KemSK source),
    Pr{let initial ← RegistrationNativeExperiment.start setup source ensureInit identityIndex identifier}[initial = sampled] *
      (match sampled with
      | none => 0
      | some initial => initialLoss configuration bounds mode first second decision budget previous
          initial selectedAccept selected)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Per supported startup sample, the uniform-root observation is within the key-schedule advantages of A+F constructed reductions of the entry client against the lazy uniform entry table. -/
theorem initial_key_hop (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first publication))
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (started : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex identifier))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity.uniformObservation configuration bounds mode
        first (RegistrationNativePlatformPublicAdapterArchivalIndexedGame.after second decision) budget previous [] initial
        selectedAccept selected).boolDistance
      (RegistrationNativePlatformPublicAdapterRootDerivationHybrid.uniform
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient configuration bounds mode first
          (RegistrationNativePlatformPublicAdapterArchivalIndexedGame.after second decision) budget previous
          initial selectedAccept selected))) ≤
      initialLoss configuration bounds mode first second decision budget previous initial selectedAccept selected := by
  rw [PqxdhServerAuthKeySchedule.advantage_congr
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entry_factor configuration bounds mode first
      (RegistrationNativePlatformPublicAdapterArchivalIndexedGame.after second decision) budget previous
      ensureInit identityIndex identifier initial started selectedAccept selected) rfl]
  exact RegistrationNativePlatformPublicAdapterRootDerivationHybrid.keySchedule_bound setup.source setup.hmac correct _ _
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entry_bounded configuration bounds mode first
      (RegistrationNativePlatformPublicAdapterArchivalIndexedGame.after second decision) budget previous
      bounded initial selectedAccept selected)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The key hop: the indexed uniform-root game and the entry game on the same startup sample are within the startup expectation of the key-schedule advantages of A+F constructed reductions. -/
theorem key_hop (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first publication))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterArchivalIndexedGame.uniformGame (n := n) configuration bounds mode
        first second decision ensureInit identityIndex identifier budget previous selectedAccept selected).boolDistance
      (entryGame (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier budget previous
        selectedAccept selected)) ≤
      loss (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier budget previous
        selectedAccept selected := by
  unfold RegistrationNativePlatformPublicAdapterArchivalIndexedGame.uniformGame entryGame loss
  apply RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average
  intro sampled started
  cases sampled with
  | none =>
    show ENNReal.ofReal ((pure false : ProbComp Bool).boolDistance (pure false)) ≤ 0
    rw [ProbComp.boolDistance_self, ENNReal.ofReal_zero]
  | some initial =>
    exact initial_key_hop configuration bounds mode first second decision ensureInit identityIndex identifier budget previous
      correct bounded initial started selectedAccept selected

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The per-startup key-stage loss is finite: at most four times A+F. -/
theorem initialLoss_le (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    initialLoss configuration bounds mode first second decision budget previous initial selectedAccept selected ≤
      ((budget.accept + budget.finish : ℕ) : ℝ≥0∞) * 4 := by
  unfold initialLoss
  calc
    _ ≤ ∑ _index ∈ Finset.range (budget.accept + budget.finish), (4 : ℝ≥0∞) :=
      Finset.sum_le_sum fun _ _ =>
        (ENNReal.ofReal_le_ofReal (keyScheduleBound_le_four _ _ _)).trans_eq (ENNReal.ofReal_ofNat 4)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The key-stage loss is finite: the startup expectation is at most four times A+F. -/
theorem loss_le (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    loss (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier budget previous
        selectedAccept selected ≤ ((budget.accept + budget.finish : ℕ) : ℝ≥0∞) * 4 := by
  unfold loss
  calc
    _ ≤ ∑' sampled : Option (RegistrationNativeExperiment.Initial n KemSK source),
        Pr{let initial ← RegistrationNativeExperiment.start setup source ensureInit identityIndex identifier}[initial = sampled] *
          (((budget.accept + budget.finish : ℕ) : ℝ≥0∞) * 4) :=
      ENNReal.tsum_le_tsum fun sampled => by
        cases sampled with
        | none => simp
        | some initial =>
          exact mul_le_mul' le_rfl (initialLoss_le configuration bounds mode first second decision budget previous
            initial selectedAccept selected)
    _ = (∑' sampled : Option (RegistrationNativeExperiment.Initial n KemSK source),
        Pr{let initial ← RegistrationNativeExperiment.start setup source ensureInit identityIndex identifier}[initial = sampled]) *
          (((budget.accept + budget.finish : ℕ) : ℝ≥0∞) * 4) := ENNReal.tsum_mul_right
    _ ≤ 1 * (((budget.accept + budget.finish : ℕ) : ℝ≥0∞) * 4) := mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl
    _ = _ := one_mul _

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The key-stage loss is finite. -/
theorem loss_ne_top (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    loss (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier budget previous
        selectedAccept selected ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofNat_ne_top)
    (loss_le configuration bounds mode first second decision ensureInit identityIndex identifier budget previous
      selectedAccept selected)

end Generic

section Targets
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEvents (lift)
variable {I KemSK P E R Error Value Out : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (identityIndex : Nat) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire
local notation "cap" => budget.cap 4 + budget.cap 5

section Lor
variable (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
local notation "observe" => RegistrationNativeLorRecordSecurity.observer setup.source.crypto canonical serverKeyId budget filter guess

/-- The LR entry game at a canonical target and event bit: the generic entry game at the decision and coordinates of `LaterDisclosurePrefix.mid`. -/
noncomputable def lorEntryGame (target : Target budget) (winning : Bool) : ProbComp Bool :=
  entryGame (n := cap) configuration bounds PqxdhDeploymentInterface.Mode.P first second (lift (observe target winning))
    (pure true) identityIndex serverKeyId budget previous target.1 target.2

/-- The LR key-stage loss at a canonical target and event bit. -/
noncomputable def lorLoss (target : Target budget) (winning : Bool) : ℝ≥0∞ :=
  loss (n := cap) configuration bounds PqxdhDeploymentInterface.Mode.P first second (lift (observe target winning))
    (pure true) identityIndex serverKeyId budget previous target.1 target.2

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The LR key hop: the prefix-hop intermediate game `LaterDisclosurePrefix.mid` is within `lorLoss` of the LR entry game. -/
theorem lor_key_hop (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (target : Target budget) (winning : Bool) :
    ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.mid configuration identityIndex serverKeyId
        bounds first second budget previous filter guess target winning).boolDistance
      (lorEntryGame configuration identityIndex serverKeyId bounds first second budget previous filter guess target winning)) ≤
      lorLoss configuration identityIndex serverKeyId bounds first second budget previous filter guess target winning :=
  key_hop (n := cap) configuration bounds PqxdhDeploymentInterface.Mode.P first second (lift (observe target winning))
    (pure true) identityIndex serverKeyId budget previous correct bounded target.1 target.2
end Lor

section App
variable (claim : Value × Out → Option (Nat × Pqxdh.Bytes))

/-- The APP entry game at a canonical target and event bit: the generic entry game at the decision and coordinates of `LaterDisclosurePrefix.appMid`. -/
noncomputable def appEntryGame (target : Target budget) (winning : Bool) : ProbComp Bool :=
  entryGame (n := cap) configuration bounds PqxdhDeploymentInterface.Mode.P first second
    (lift (if winning then RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget claim target
      else fun result => RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical serverKeyId budget claim target
        result.1 result.2)) (pure true)
    identityIndex serverKeyId budget previous target.1 target.2

/-- The APP key-stage loss at a canonical target and event bit. -/
noncomputable def appLoss (target : Target budget) (winning : Bool) : ℝ≥0∞ :=
  loss (n := cap) configuration bounds PqxdhDeploymentInterface.Mode.P first second
    (lift (if winning then RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget claim target
      else fun result => RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical serverKeyId budget claim target
        result.1 result.2)) (pure true)
    identityIndex serverKeyId budget previous target.1 target.2

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The APP key hop: the prefix-hop intermediate game `LaterDisclosurePrefix.appMid` is within `appLoss` of the APP entry game. -/
theorem app_key_hop (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (target : Target budget) (winning : Bool) :
    ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.appMid configuration identityIndex serverKeyId
        bounds first second budget previous claim target winning).boolDistance
      (appEntryGame configuration identityIndex serverKeyId bounds first second budget previous claim target winning)) ≤
      appLoss configuration identityIndex serverKeyId bounds first second budget previous claim target winning :=
  key_hop (n := cap) configuration bounds PqxdhDeploymentInterface.Mode.P first second
    (lift (if winning then RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget claim target
      else fun result => RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical serverKeyId budget claim target
        result.1 result.2)) (pure true)
    identityIndex serverKeyId budget previous correct bounded target.1 target.2
end App

end Targets

#guard_full_output_values entryGame includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient,
  RegistrationNativePlatformPublicAdapterRootDerivationHybrid.uniform, RegistrationNativeExperiment.start]
#guard_full_output_values entryGame excludes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.root,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore]
#guard_full_output_values initial_key_hop includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entry_factor,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entry_bounded,
  RegistrationNativePlatformPublicAdapterRootDerivationHybrid.keySchedule_bound, PqxdhServerAuthKeySchedule.advantage_congr]
#guard_full_output_values key_hop includes [initial_key_hop, RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average]
#guard_full_output_values loss_le includes [initialLoss_le, OracleComp.tsum_prEvent_le_one]
#guard_full_output_values lor_key_hop includes [key_hop]
#guard_full_output_values app_key_hop includes [key_hop]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.initialLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.initialLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.entryGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.entryGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.loss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.initial_key_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.initial_key_hop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.key_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.key_hop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.initialLoss_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.initialLoss_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.loss_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.loss_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.loss_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.loss_ne_top

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lorEntryGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lorEntryGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lorLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lorLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lor_key_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lor_key_hop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.appEntryGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.appEntryGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.appLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.appLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.app_key_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.app_key_hop
