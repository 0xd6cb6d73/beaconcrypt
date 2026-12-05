-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity
import Mathlib.Tactic.Linarith
/-! Complete actual initialized source archival games inherit the constructed root-distribution comparison after averaging the same original startup sample, including constructor refusal. The post observer retains the original first result and normalized classical disclosure. Final record-event fairness and root/material alias losses remain separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open ENNReal
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame
private theorem average {A : Type} (prior : ProbComp A) (left right : A → ProbComp Bool)
    (error : A → ℝ≥0∞)
    (pointwise : ∀ context ∈ support prior, 𝒟[left context] {true} ≤ 𝒟[right context] {true} + error context) :
    𝒟[prior >>= left] {true} ≤ 𝒟[prior >>= right] {true} +
      ∑' context, Pr{let sampled ← prior}[sampled = context] * error context := by
  simp only [← prEvent_eq_evalDist_singleton _ true] at pointwise ⊢
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' context, Pr{let sampled ← prior}[sampled = context] *
        (Pr{let marked ← right context}[marked = true] + error context) :=
      ENNReal.tsum_le_tsum fun context => by
        by_cases supported : context ∈ support prior
        · exact mul_le_mul' le_rfl (pointwise context supported)
        · simp only [prEvent_eq_zero_of_not_mem_support _ supported, zero_mul, le_refl]
    _ = _ := by simp only [mul_add, ENNReal.tsum_add]

private theorem distance_of_directions (real ideal : ProbComp Bool) (error : ℝ≥0∞)
    (upper : 𝒟[real] {true} ≤ 𝒟[ideal] {true} + error)
    (lower : 𝒟[ideal] {true} ≤ 𝒟[real] {true} + error) :
    ENNReal.ofReal (real.boolDistance ideal) ≤ error := by
  by_cases finite : error = ⊤
  · rw [finite]
    exact le_top
  · have realFinite : 𝒟[real] {true} ≠ ⊤ := by
      rw [← prEvent_eq_evalDist_singleton _ true]
      exact prEvent_ne_top _
    have idealFinite : 𝒟[ideal] {true} ≠ ⊤ := by
      rw [← prEvent_eq_evalDist_singleton _ true]
      exact prEvent_ne_top _
    have first := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨idealFinite, finite⟩) upper
    have second := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨realFinite, finite⟩) lower
    rw [ENNReal.toReal_add idealFinite finite] at first
    rw [ENNReal.toReal_add realFinite finite] at second
    apply (ENNReal.ofReal_le_iff_le_toReal finite).mpr
    exact abs_le.mpr ⟨by linarith, by linarith⟩

open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)



open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {Value Out : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (decision : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Out → Bool)

noncomputable def after (publication : RegistrationNativeExperiment.Public)
    (result : RustM (Value × RegistrationNativeLedger.State)) (reveal : Reveal) :
    OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool := do
  let output ← second publication (Prod.fst <$> result) reveal
  pure (decision publication result output)

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The native archival observer's first-result and post-output decision is exactly the constructed whole root client's observation, preserving the same terminal backend through post work. -/
theorem native_observation (initial : RegistrationNativeExperiment.Initial n KemSK source) (previous : P) :
    Prod.fst <$> (RegistrationNativePlatformPublicAdapterArchivalInitialized.afterInitial configuration bounds mode first second
      (fun publication result _ output _ => decision publication result output) initial).run previous =
      RegistrationNativePlatformPublicAdapterArchivalKemExecution.native configuration initial.created initial.credential
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)
        (after second decision initial.public) ((initial.state, previous), []) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialized.afterInitial
    RegistrationNativePlatformPublicAdapterArchivalKemExecution.native
  simp only [StateT.run, map_bind, bind_pure_comp, Functor.map_map]
  apply bind_congr
  intro result
  simp only [after, bind_pure_comp, simulateQ_map]
  change _ = Prod.fst <$> (Functor.map _ _ : StateT _ ProbComp _).run _
  rw [StateT.run_map, Functor.map_map]
  rfl

variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (identifier : U64)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State)

noncomputable def nativeGame : ProbComp Bool :=
  Prod.fst <$> (RegistrationNativePlatformPublicAdapterArchivalInitialized.game (n := n) configuration ensureInit identityIndex identifier
    bounds mode first second (fun publication result _ output _ => decision publication result output)).run previous

noncomputable def uniformGame (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : ProbComp Bool := do
  let sampled ← RegistrationNativeExperiment.start (n := n) setup source ensureInit identityIndex identifier
  match sampled with
  | none => pure false
  | some initial => RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity.uniformObservation configuration bounds mode first (after second decision) budget previous [] initial selectedAccept selected

noncomputable def loss (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : ℝ≥0∞ :=
  ∑' sampled : Option (RegistrationNativeExperiment.Initial n KemSK source),
    Pr{let initial ← RegistrationNativeExperiment.start setup source ensureInit identityIndex identifier}[initial = sampled] *
      (match sampled with
      | none => 0
      | some initial => ENNReal.ofReal (RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity.rootLoss configuration
          bounds mode first (after second decision) budget previous book [] initial selectedAccept selected))

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The initialized native game is exactly the same startup sample followed by the complete native first/reveal/post observation; refusal retains its original false branch. -/
theorem native_game : nativeGame (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier previous = (do
    let sampled ← RegistrationNativeExperiment.start (n := n) setup source ensureInit identityIndex identifier
    match sampled with
    | none => pure false
    | some initial => RegistrationNativePlatformPublicAdapterArchivalKemExecution.native configuration initial.created initial.credential (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after second decision initial.public) ((initial.state, previous), [])) := by
  dsimp only [nativeGame, RegistrationNativePlatformPublicAdapterArchivalInitialized.game, StateT.run]
  rw [map_bind]
  apply bind_congr
  intro sampled
  cases sampled with
  | none => rfl
  | some initial => exact native_observation configuration bounds mode first second decision initial previous

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The full initialized native archival observation has a forward success-mass comparison with the same startup mixture of uniform-root clients and explicit expected primitive losses. -/
theorem native_forward (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first publication))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    𝒟[nativeGame (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier previous] {true} ≤
      𝒟[uniformGame (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier budget previous selectedAccept selected] {true} +
      loss (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier budget previous book selectedAccept selected := by
  rw [native_game]
  unfold uniformGame loss
  apply average
  intro sampled started
  cases sampled with
  | none => exact le_add_right (le_refl (𝒟[(pure false : ProbComp Bool)] {true}))
  | some initial =>
    have close := RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity.native_uniform_bound configuration
      bounds mode first (after second decision) budget previous book [] correct functional ensureInit identityIndex identifier initial started
      (bounded initial.public) selectedAccept selected
    exact (ProbComp.evalDist_apply_true_le_add_ofReal_boolDistance _ _).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal close))

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The same actual initialized native observation has the reverse comparison with exactly the same startup-weighted primitive losses. -/
theorem native_reverse (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first publication))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    𝒟[uniformGame (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier budget previous selectedAccept selected] {true} ≤
      𝒟[nativeGame (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier previous] {true} +
      loss (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier budget previous book selectedAccept selected := by
  rw [native_game]
  unfold uniformGame loss
  apply average
  intro sampled started
  cases sampled with
  | none => exact le_add_right (le_refl (𝒟[(pure false : ProbComp Bool)] {true}))
  | some initial =>
    have close := RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity.native_uniform_bound configuration
      bounds mode first (after second decision) budget previous book [] correct functional ensureInit identityIndex identifier initial started
      (bounded initial.public) selectedAccept selected
    have reversed := ProbComp.evalDist_apply_true_le_add_ofReal_boolDistance
      (RegistrationNativePlatformPublicAdapterArchivalIndexedNativeSecurity.uniformObservation configuration bounds mode first
        (after second decision) budget previous [] initial selectedAccept selected)
      (RegistrationNativePlatformPublicAdapterArchivalKemExecution.native configuration initial.created initial.credential
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)
        (after second decision initial.public) ((initial.state, previous), []))
    rw [ProbComp.boolDistance_comm] at reversed
    exact reversed.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal close))

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
  (AdapterServerConstructorStartup.edCore ensureInit))
variable (rng : R)

noncomputable def sourceGame : ProbComp Bool :=
  Prod.fst <$> (RegistrationNativePlatformPublicAdapterArchivalExecution.game (n := n) configuration identityIndex identifier rng
    bounds mode first second (fun publication output result _ => decision publication (Prod.fst <$> output.1) result)).run previous

include objects serverEd in
/-- The complete archival game is the actual current initialized source game with its original first reply, normalized reveal and adaptive post client; erasure is derived from source semantics. -/
theorem source_game : sourceGame (n := n) configuration bounds mode first second decision identityIndex identifier previous rng =
    nativeGame (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier previous := by
  have same := RegistrationNativePlatformPublicAdapterArchivalInitialized.game_source (n := n) configuration objects ensureInit serverEd
    identityIndex identifier rng bounds mode first second (fun publication result _ output _ => decision publication result output)
  exact (congrArg (fun work : StateT P ProbComp Bool => Prod.fst <$> work.run previous) same).symm

include objects serverEd in
/-- The complete actual initialized current-adapter archival game has a forward comparison to the indexed consistent uniform-root experiment. The loss is only the same-startup expectation of explicit ordinary KEM, correctness, correlated Extract and A+F Expand terms. -/
theorem source_forward (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first publication))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    𝒟[sourceGame (n := n) configuration bounds mode first second decision identityIndex identifier previous rng] {true} ≤
      𝒟[uniformGame (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier budget previous selectedAccept selected] {true} +
      loss (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier budget previous book selectedAccept selected := by
  rw [source_game configuration bounds mode first second decision ensureInit identityIndex identifier previous objects serverEd rng]
  exact native_forward configuration bounds mode first second decision ensureInit identityIndex identifier budget previous book
    correct functional bounded selectedAccept selected

include objects serverEd in
/-- The reverse comparison for the same complete actual initialized archival game uses the identical primitive loss and preserves all original ordinary modes, tests, fresh messages and post services. -/
theorem source_reverse (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first publication))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    𝒟[uniformGame (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier budget previous selectedAccept selected] {true} ≤
      𝒟[sourceGame (n := n) configuration bounds mode first second decision identityIndex identifier previous rng] {true} +
      loss (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier budget previous book selectedAccept selected := by
  rw [source_game configuration bounds mode first second decision ensureInit identityIndex identifier previous objects serverEd rng]
  exact native_reverse configuration bounds mode first second decision ensureInit identityIndex identifier budget previous book
    correct functional bounded selectedAccept selected

include objects serverEd in
/-- The exact initialized current-source archival observation has its two-sided Boolean distance bound to the constructed uniform-root experiment, with no final event-fairness assumption. -/
theorem source_distance (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first publication))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    ENNReal.ofReal ((sourceGame (n := n) configuration bounds mode first second decision identityIndex identifier previous rng).boolDistance
      (uniformGame (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier budget previous selectedAccept selected)) ≤
      loss (n := n) configuration bounds mode first second decision ensureInit identityIndex identifier budget previous book selectedAccept selected := by
  exact distance_of_directions _ _ _
    (source_forward configuration bounds mode first second decision ensureInit identityIndex identifier budget previous book objects serverEd rng
      correct functional bounded selectedAccept selected)
    (source_reverse configuration bounds mode first second decision ensureInit identityIndex identifier budget previous book objects serverEd rng
      correct functional bounded selectedAccept selected)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.native_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.native_observation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.native_game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.native_game

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.native_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.native_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.native_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.native_reverse

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.source_game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.source_game

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.source_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.source_forward

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.source_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.source_reverse

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.source_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame.source_distance

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedGame
