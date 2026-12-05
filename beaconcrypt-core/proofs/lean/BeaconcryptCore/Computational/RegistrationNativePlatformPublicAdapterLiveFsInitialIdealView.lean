-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness

/-!
The whole-run view of the initial ideal experiment, the split of its decision, and its fairness.

The view of a run keeps exactly what the initial decision reads: the publication, the adversary value, the client part of the projection (stop core, selected challenge, transcript, source ordinal, and the private application entries by length only) and the truncated World. A run whose client stop flag or escape receipt is set, and a failed startup, have the fixed failed view, which is not eligible. On every supported run of the flattened ideal, the winning decision is eligibility together with the condition that the adversary's guess equals the bit, and the eligibility decision is eligibility; on bad runs both sides are false because a bad run is never decided as winning.

The view of a run is a function of the masked projected outcome of the flattened handler, with the startup world fixed. The masked projection theorem of the previous step therefore gives the same law of the view for both bits, after binding the common startup, preparation and World first. A uniform bit is independent of a bit-free view, so the winning probability of the bit-averaged random CTX endpoint is exactly half its eligibility probability. All statements are exact equalities with no loss and no premise.
-/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (StateGI)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject (clientView piI badT TauI)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore (FlatStateI badI)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat (RI ZI postI badOut flagOut initialIdealRun
  initialIdealLazy runZ initialFlatAt s0I initial_ideal_run initial_flat)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildClear (decision_bad)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealSteps (initial_masked)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute (initialCtxDecision)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)

section View
variable {source : RegistrationNativeMldsa.Source} {KemSK Value : Type}

/-- The client part of the projection: stop core, selected challenge, transcript, application lengths, source ordinal. -/
abbrev ClientI (source : RegistrationNativeMldsa.Source) (KemSK : Type) :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ViewType (clientView (source := source) (KemSK := KemSK))

/-- The view of a run: publication, adversary value, client part and truncated World; `none` is the failed view. -/
abbrev ViewI (source : RegistrationNativeMldsa.Source) (KemSK Value : Type) :=
  Option (RegistrationNativeExperiment.Public × (Value × (ClientI source KemSK × CellService.World)))

/-- The fixed failed view of flagged, escaped and failed-startup runs. -/
def failedView : ViewI source KemSK Value := none

/-- A client state with the projected fields and no application entries; the decision reads only the stop core and the selected challenge. -/
def restoreG (client : ClientI source KemSK) : StateGI CellService.Handle source KemSK :=
  ⟨client.1, client.2.1, client.2.2.1, [], client.2.2.2.2⟩

/-- The view of a run with its escape receipt. Every flagged or escaped run has the failed view. -/
def initialView (r : RI source KemSK Value × Bool) : ViewI source KemSK Value :=
  if flagOut r.1 || r.2 then failedView else
    r.1.map fun packet => (packet.1.1, (packet.1.2.1, (clientView packet.1.2.2, packet.2)))

/-- The view read from a masked projected outcome at a fixed startup world; a masked outcome has the failed view. -/
def viewM {n : Nat} {P Rng : Type} [PublicWrapperPlatform.Material] [PublicWrapperPlatform.Platform]
    [AdapterInitEdPrimitive.Operations] (z : ZI n source KemSK Rng) :
    Option (Value × TauI n source P KemSK) → ViewI source KemSK Value
  | none => failedView
  | some (value, tau) => some (z.1.initial.public, (value, (tau.1,
      RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate .serverToBeacon 0 z.2.2)))

/-- The view of a run factors through the masked projected outcome of the flattened handler. -/
theorem view_factor {n : Nat} {P Rng : Type} [PublicWrapperPlatform.Material] [PublicWrapperPlatform.Platform]
    [AdapterInitEdPrimitive.Operations] (z : ZI n source KemSK Rng) (x : Value × FlatStateI n source P KemSK) :
    initialView (postI z x) = viewM z (maskOut badT (Prod.map id piI x)) := by
  rcases x with ⟨value, s⟩
  cases flag : s.1.1.core.flag <;> cases escape : s.2 <;>
    simp [initialView, postI, flagOut, maskOut, badT, piI, clientView, viewM, flag, escape]

variable {budget : PqxdhDeploymentInterface.Budget}
variable (fixed : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
variable (target : Session budget) (index : Fin (budget.accept + budget.finish))

/-- Eligibility of a view: the initial eligibility decision on the restored client; the failed view is not eligible. -/
noncomputable def eligI : ViewI source KemSK Value → Bool
  | none => false
  | some (publication, (value, (client, world))) =>
      initialCtxDecision fixed guess target false index false (some ((publication, (value, restoreG client)), world))

/-- The adversary's guess on the publication and value of a view; the failed view guesses false. -/
def guessI : ViewI source KemSK Value → Bool
  | none => false
  | some (publication, (value, _)) => guess publication value

/-- The failed view is not eligible. -/
theorem failed_elig : eligI fixed guess target index (failedView : ViewI source KemSK Value) = false := rfl

/-- The decision reads the client only through its stop core and selected challenge. -/
theorem restore_decision (bit winning : Bool) (publication : RegistrationNativeExperiment.Public) (value : Value)
    (client : StateGI CellService.Handle source KemSK) (world : CellService.World) :
    initialCtxDecision fixed guess target bit index winning
        (some ((publication, (value, restoreG (clientView client))), world)) =
      initialCtxDecision fixed guess target bit index winning (some ((publication, (value, client)), world)) := by
  cases client
  rfl

/-- The eligibility decision does not read the bit. -/
theorem decision_false_bit (bit : Bool) (r : RI source KemSK Value) :
    initialCtxDecision fixed guess target bit index false r = initialCtxDecision fixed guess target false index false r := by
  rcases r with _ | _
  · rfl
  · rfl

/-- The winning decision is the eligibility decision together with the condition that the guess equals the bit. -/
theorem decision_true (bit : Bool) (r : RI source KemSK Value) :
    initialCtxDecision fixed guess target bit index true r =
      (initialCtxDecision fixed guess target false index false r &&
        decide (r.any (fun packet => guess packet.1.1 packet.1.2.1) = bit)) := by
  rcases r with _ | ⟨⟨publication, value, client⟩, world⟩
  · rfl
  · simp only [initialCtxDecision, RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.decisionOf,
      RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event,
      RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute.initialOk,
      RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.eligibleCorrectH, ite_true, Bool.false_eq_true, ite_false,
      Option.any_some]
    cases decide (guess publication value = bit) <;> simp

/-- Off the bad runs, the decision splits pointwise into eligibility and guess. -/
theorem split_good (bit : Bool) (r : RI source KemSK Value × Bool) (good : ¬ badOut r) :
    initialCtxDecision fixed guess target bit index true r.1 =
        (eligI fixed guess target index (initialView r) && decide (guessI guess (initialView r) = bit)) ∧
      initialCtxDecision fixed guess target bit index false r.1 = eligI fixed guess target index (initialView r) := by
  rcases r with ⟨packet, escape⟩
  have flag : flagOut packet = false := by
    cases h : flagOut packet
    · rfl
    · exact absurd (Or.inl h) good
  have clear : escape = false := by
    cases escape
    · rfl
    · exact absurd (Or.inr rfl) good
  subst clear
  rw [decision_true, decision_false_bit]
  rcases packet with _ | ⟨⟨publication, value, client⟩, world⟩
  · constructor <;> rfl
  · simp only [initialView, flag, Bool.or_false, Bool.false_eq_true, ite_false, Option.map_some, eligI, guessI,
      restore_decision, Option.any_some]
    refine ⟨?_, ?_⟩ <;> trivial

/-- A bad run has the failed view. -/
theorem view_bad (r : RI source KemSK Value × Bool) (bad : badOut r) : initialView r = failedView := by
  have flagged : (flagOut r.1 || r.2) = true := by
    rcases bad with h | h <;> simp [h]
  simp only [initialView, flagged, ite_true]

end View

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Rng Error Value : Type}
variable {base : OracleSpec I}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := Rng) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
variable (identityIndex : Nat) (identifier : U64) (rng : Rng) (previous : P)
variable (target : Session budget) (bit : Bool) (index : Fin (budget.accept + budget.finish))

/-- On every supported run of the flattened initial ideal, the winning decision is eligibility of the view and the guess hitting the bit, and the eligibility decision is eligibility of the view. -/
theorem initial_decision_split :
    (∀ r ∈ support (initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous target bit index),
      initialCtxDecision setup.source guess target bit index true r.1 =
        (eligI setup.source guess target index (initialView r) && decide (guessI guess (initialView r) = bit))) ∧
    (∀ r ∈ support (initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous target bit index),
      initialCtxDecision setup.source guess target bit index false r.1 = eligI setup.source guess target index (initialView r)) := by
  constructor
  · intro r reached
    by_cases bad : badOut r
    · rw [decision_bad configuration adversary guess identityIndex identifier rng previous target bit index true r reached bad,
        view_bad r bad, failed_elig]
      rfl
    · exact (split_good setup.source guess target index bit r bad).1
  · intro r reached
    by_cases bad : badOut r
    · rw [decision_bad configuration adversary guess identityIndex identifier rng previous target bit index false r reached bad,
        view_bad r bad, failed_elig]
    · exact (split_good setup.source guess target index bit r bad).2

/-- The common law of the view: the view of the flattened run at bit false. -/
noncomputable def initialIdealCommon : ProbComp (ViewI source KemSK Value) :=
  initialView <$> initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous target false index

omit [AdapterServerConstructorPrimitive.Standard] in
/-- At a fixed startup world, the view of the flattened run has the same law for both bits. -/
theorem view_runZ (z : ZI n source KemSK Rng) :
    initialView <$> runZ configuration adversary previous target false index z =ᵈ
      initialView <$> runZ configuration adversary previous target true index z := by
  unfold runZ initialFlatAt
  simp only [Functor.map_map, view_factor]
  have masked := (initial_masked (RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat.zCfg configuration target z)
    index.val target z.2.2 (adversary z.1.initial.public) (s0I previous z.1)).map (viewM z)
  simpa only [Functor.map_map, Function.comp_def] using masked

/-- The view of the flattened initial ideal run has the same law for both bits, with the startup, preparation and World bound first. -/
theorem initial_ideal_view :
    ∀ bit, initialView <$> initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous target bit index =ᵈ
      initialIdealCommon (n := n) configuration adversary identityIndex identifier rng previous target index := by
  intro bit
  cases bit
  · exact EvalDistEq.refl _
  · refine EvalDistEq.symm ?_
    unfold initialIdealCommon initialIdealRun
    simp only [map_bind]
    refine EvalDistEq.bind_right _ fun actual => ?_
    rcases actual.val.1.ready with _ | ready
    · exact EvalDistEq.refl _
    · simp only [map_bind]
      refine EvalDistEq.bind_right _ fun prepared => ?_
      refine EvalDistEq.bind_right _ fun world => ?_
      exact view_runZ configuration adversary previous target index (ready, prepared, world)

/-- The true mass of the bit-averaged random CTX endpoint is the probability of the decision on the flattened run under a uniform bit. -/
theorem avg_pr (winning : Bool) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialIdealAvg (n := n) configuration adversary guess
        identityIndex identifier rng previous target index winning] {true} =
      Pr{let selected ← $ᵗ Bool; let r ← initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous target selected index}[
          initialCtxDecision setup.source guess target selected index winning r.1 = true] := by
  rw [← prEvent_eq_evalDist_singleton]
  unfold RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialIdealAvg
  rw [map_bind]
  apply prEvent_bind_congr_of_support
  intro selected _
  rw [initial_ideal_run, Functor.map_map]
  have flat := (initial_flat (n := n) configuration adversary identityIndex identifier rng previous target selected
    index).prEvent_eq (fun r => initialCtxDecision setup.source guess target selected index winning r = true)
  simpa only [prEvent_map, Function.comp_def] using flat

/-- Fairness of the initial ideal: the winning mass of the bit-averaged random CTX endpoint is exactly half its eligibility mass. -/
theorem initial_fair :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialIdealAvg (n := n) configuration adversary guess
        identityIndex identifier rng previous target index true] {true} =
      2⁻¹ * 𝒟[RegistrationNativePlatformPublicAdapterLiveFsInitialCtx.initialIdealAvg (n := n) configuration adversary guess
        identityIndex identifier rng previous target index false] {true} := by
  rw [avg_pr, avg_pr]
  have left :
      Pr{let selected ← $ᵗ Bool; let r ← initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous target selected index}[
          initialCtxDecision setup.source guess target selected index true r.1 = true] =
      Pr{let selected ← $ᵗ Bool; let r ← initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous target selected index}[
          eligI setup.source guess target index (initialView r) = true ∧ guessI guess (initialView r) = selected] := by
    apply prEvent_bind_congr_of_support
    intro selected _
    apply prEvent_congr_of_support
    intro r reached
    rw [(initial_decision_split configuration adversary guess identityIndex identifier rng previous target selected
      index).1 r reached, Bool.and_eq_true, decide_eq_true_eq]
  have right :
      Pr{let selected ← $ᵗ Bool; let r ← initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous target selected index}[
          initialCtxDecision setup.source guess target selected index false r.1 = true] =
      Pr{let selected ← $ᵗ Bool; let r ← initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous target selected index}[
          eligI setup.source guess target index (initialView r) = true] := by
    apply prEvent_bind_congr_of_support
    intro selected _
    apply prEvent_congr_of_support
    intro r reached
    rw [(initial_decision_split configuration adversary guess identityIndex identifier rng previous target selected
      index).2 r reached]
  rw [left, right]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealFairness.projected_fair
    (fun selected => initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous target selected index)
    initialView (initialIdealCommon (n := n) configuration adversary identityIndex identifier rng previous target index)
    (initial_ideal_view configuration adversary identityIndex identifier rng previous target index)
    (fun view => eligI setup.source guess target index view = true) (guessI guess)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView

-- dependency guards
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.ClientI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.ClientI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.ViewI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.ViewI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.failedView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.failedView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.restoreG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.restoreG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.initialView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.initialView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.viewM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.viewM

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.view_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.view_factor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.eligI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.eligI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.guessI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.guessI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.failed_elig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.failed_elig

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.restore_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.restore_decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.decision_false_bit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.decision_false_bit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.decision_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.decision_true

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.split_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.split_good

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.view_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.view_bad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.initial_decision_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.initial_decision_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.initialIdealCommon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.initialIdealCommon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.view_runZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.view_runZ

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.initial_ideal_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.initial_ideal_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.avg_pr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.avg_pr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.initial_fair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealView.initial_fair
