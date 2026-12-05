-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat

/-! Whole-run bookkeeping for the escape receipt of the flattened initial run. Once a challenge is admitted the client keeps the same captured challenge forever, and an admitted challenge always records one. The escape receipt can only be raised by the admitted challenge itself. Hence the whole-run question "can a run that raised the escape receipt still have captured the hidden root?" reduces, by an induction over the adaptive run, to a question about the single admitted challenge call, asked at the states that satisfy any invariant of the flattened handler (`escape_root_run`). On the decision side, the initial decision requires the captured challenge root to be the hidden root (`decision_root_false`). The one-call question itself (the challenge Build of a session whose captured token is the hidden root issues no known-key seal and no frame without a selected seal) is a property of the Word and is not proved here. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (escape_result)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore (FlatCore FlatStateI innerI initialFlat escapeI
  escapeI_admitted)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat (RI)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (StateGI initialG capturedRoot)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute (initialCtxDecision initialOk)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)

section Client
variable {source : RegistrationNativeMldsa.Source} {KemSK ObsT : Type}

/-- Once a challenge is selected, every initial client query keeps exactly that selection. -/
theorem initial_selected_keeps (lastOf : ObsT → Option CellService.Handle) (refused : Option Nat) (bit : Bool)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (before : StateGI CellService.Handle source KemSK)
    (held : RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.DispatchH CellService.Handle)
    (kept : before.selected = some held)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Range query ×
      StateGI CellService.Handle source KemSK)
    (supported : result ∈ support ((initialG lastOf refused bit query).run before)) :
    result.2.selected = some held := by
  cases query with
  | inl query => cases query with
    | inl ordinary =>
      simp only [initialG, StateT.run] at supported
      obtain ⟨reached, _, returned⟩ := mem_support_bind_peel _ _ supported
      have same := eq_of_mem_support_pure _ returned
      subst result
      exact kept
    | inr challenge => cases challenge with
      | build session left right =>
        simp only [initialG, StateT.run] at supported
        split at supported
        · next admitted => simp [kept] at admitted
        · have same := eq_of_mem_support_pure _ supported
          subst result
          exact kept
  | inr request =>
    simp only [initialG, StateT.run] at supported
    obtain ⟨reached, _, returned⟩ := mem_support_bind_peel _ _ supported
    have same := eq_of_mem_support_pure _ returned
    subst result
    exact kept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.initial_selected_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.initial_selected_keeps

/-- An admitted challenge (nothing selected before, admissible lengths) records a selection. -/
theorem initial_admitted_selects (lastOf : ObsT → Option CellService.Handle) (refused : Option Nat) (bit : Bool)
    (session : Nat) (left right : Slice U8) (before : StateGI CellService.Handle source KemSK)
    (fresh : before.selected = none)
    (admissible : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Range
        (.inl (.inr (.build session left right))) × StateGI CellService.Handle source KemSK)
    (supported : result ∈ support ((initialG lastOf refused bit (.inl (.inr (.build session left right)))).run before)) :
    result.2.selected.isSome = true := by
  simp only [initialG, StateT.run] at supported
  split at supported
  · obtain ⟨reached, _, returned⟩ := mem_support_bind_peel _ _ supported
    have same := eq_of_mem_support_pure _ returned
    subst result
    rfl
  · next refusedHere => simp [fresh, admissible] at refusedHere

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.initial_admitted_selects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.initial_admitted_selects

end Client

/-- The escape-receipt invariant: a raised receipt comes with a recorded challenge whose captured root is not the hidden root. -/
def EscapeClear {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (state : FlatStateI n source P KemSK) : Prop :=
  state.2 = true → state.1.1.selected.isSome = true ∧ capturedRoot state.1.1 ≠ some .root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.EscapeClear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.EscapeClear

section Run
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World) (bit : Bool)

/-- The one-call slot property of the admitted challenge at the states of an invariant `good`: if the reached captured root is the hidden root, the call raised no escape mark. -/
def SlotCall (good : FlatCore n source P KemSK → Prop) : Prop :=
  ∀ (before : FlatCore n source P KemSK) (session : Nat) (left right : Slice U8), good before →
    before.1.selected = none →
    RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right →
    ∀ result ∈ support ((innerI cfg rootIndex target world bit (.inl (.inr (.build session left right)))).run before),
      capturedRoot result.2.1 = some .root →
        escapeI (.inl (.inr (.build session left right))) before result.2 = false

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.SlotCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.SlotCall

/-- One flattened step preserves an invariant of the counted handler together with the escape-receipt invariant, given the one-call slot property on that invariant. -/
theorem escape_root_step (good : FlatCore n source P KemSK → Prop)
    (goodStep : ∀ query (before : FlatCore n source P KemSK), good before →
      ∀ result ∈ support ((innerI cfg rootIndex target world bit query).run before), good result.2)
    (slot : SlotCall cfg rootIndex target world bit good)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Domain)
    (before : FlatStateI n source P KemSK) (entering : good before.1 ∧ EscapeClear before)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)).Range query ×
      FlatStateI n source P KemSK)
    (reached : result ∈ support ((initialFlat cfg rootIndex target world bit query).run before)) :
    good result.2.1 ∧ EscapeClear result.2 := by
  obtain ⟨called, stamped⟩ := escape_result _ _ query before result reached
  have client := RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore.stack_support _ _ query before.1
    (result.1, result.2.1) called
  refine ⟨goodStep query before.1 entering.1 (result.1, result.2.1) called, ?_⟩
  intro raised
  cases already : before.2 with
  | true =>
      obtain ⟨recorded, notRoot⟩ := entering.2 already
      obtain ⟨held, kept⟩ := Option.isSome_iff_exists.mp recorded
      have same : result.2.1.1.selected = some held := initial_selected_keeps last (some target.2.val) bit query before.1.1 held kept
        (result.1, result.2.1.1) client
      refine ⟨by rw [same]; rfl, ?_⟩
      have captured : capturedRoot result.2.1.1 = capturedRoot before.1.1 := by
        simp only [capturedRoot, same, kept]
      rw [captured]
      exact notRoot
  | false =>
      rw [stamped, already, Bool.false_or] at raised
      obtain ⟨fresh, session, left, right, rfl, admissible⟩ := escapeI_admitted _ before.1 result.2.1 raised
      have selects := initial_admitted_selects last (some target.2.val) bit session left right before.1.1 fresh
        admissible (result.1, result.2.1.1) client
      refine ⟨selects, fun rooted => ?_⟩
      have cleared := slot before.1 session left right entering.1 fresh admissible (result.1, result.2.1) called rooted
      rw [cleared] at raised
      exact Bool.false_ne_true raised

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.escape_root_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.escape_root_step

/-- Whole-run reduction: every final state of the flattened run from a state satisfying both invariants satisfies the escape-receipt invariant, given an invariant of the counted handler and the one-call slot property on it. -/
theorem escape_root_run {A : Type} (good : FlatCore n source P KemSK → Prop)
    (goodStep : ∀ query (before : FlatCore n source P KemSK), good before →
      ∀ result ∈ support ((innerI cfg rootIndex target world bit query).run before), good result.2)
    (slot : SlotCall cfg rootIndex target world bit good)
    (program : OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) A)
    (before : FlatStateI n source P KemSK) (entering : good before.1 ∧ EscapeClear before) :
    ∀ result ∈ support ((simulateQ (initialFlat cfg rootIndex target world bit) program).run before),
      EscapeClear result.2 :=
  fun result reached => (OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (initialFlat cfg rootIndex target world bit) (fun state => good state.1 ∧ EscapeClear state)
    (fun query state held step stepReached =>
      escape_root_step cfg rootIndex target world bit good goodStep slot query state held step stepReached)
    program entering result reached).2

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.escape_root_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.escape_root_run

end Run

section Decision
variable {source : RegistrationNativeMldsa.Source} {KemSK Value : Type} {budget : PqxdhDeploymentInterface.Budget}
variable (fixed : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
variable (target : Session budget) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool)

/-- The initial decision is false unless the captured challenge root is the hidden root. -/
theorem decision_root_false
    (packet : (RegistrationNativeExperiment.Public × (Value × StateGI CellService.Handle source KemSK)) × CellService.World)
    (other : capturedRoot packet.1.2.2 ≠ some .root) :
    initialCtxDecision fixed guess target bit index winning (some packet) = false := by
  rcases packet with ⟨⟨publication, value, client⟩, world⟩
  simp [initialCtxDecision, RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.decisionOf,
    RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, initialOk, other]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.decision_root_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.decision_root_false

end Decision

section Assembly
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat (ZI s0I zCfg postI runZ initialFlatAt initialIdealRun)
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
variable (target : Session budget) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool)

/-- Reduction of `challenge_slot` to the one-call slot property: given, for every sampled startup world, an invariant of the counted handler that holds initially and the one-call slot property on it, every winning result of the flattened ideal run has a clear escape receipt. -/
theorem challenge_slot_of (good : ZI n source KemSK Rng → FlatCore n source P KemSK → Prop)
    (goodInit : ∀ z, good z (s0I previous z.1).1)
    (goodStep : ∀ z query (before : FlatCore n source P KemSK), good z before →
      ∀ result ∈ support ((innerI (zCfg configuration target z) index.val target z.2.2 bit query).run before),
        good z result.2)
    (slot : ∀ z, SlotCall (zCfg configuration target z) index.val target z.2.2 bit (good z)) :
    ∀ r ∈ support (initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous
        target bit index),
      initialCtxDecision setup.source guess target bit index winning r.1 = true → r.2 = false := by
  intro r reached decided
  simp only [initialIdealRun, mem_support_bind_iff] at reached
  obtain ⟨actual, _, reached⟩ := reached
  split at reached
  · rw [eq_of_mem_support_pure _ reached]
  · next ready _ =>
    simp only [mem_support_bind_iff] at reached
    obtain ⟨prepared, _, world, _, reached⟩ := reached
    simp only [runZ, support_map, Set.mem_image] at reached
    obtain ⟨x, flat, rfl⟩ := reached
    have clear := escape_root_run (zCfg configuration target (ready, prepared, world)) index.val target world bit
      (good (ready, prepared, world)) (goodStep (ready, prepared, world)) (slot (ready, prepared, world))
      (adversary ready.initial.public) (s0I previous ready)
      ⟨goodInit (ready, prepared, world), fun raised => absurd raised Bool.false_ne_true⟩ x flat
    cases escaped : x.2.2 with
    | false => exact escaped
    | true =>
        have other := (clear escaped).2
        have refuted := decision_root_false setup.source guess target bit index winning
          ((ready.initial.public, (x.1, x.2.1.1)),
            RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate .serverToBeacon 0 world) other
        simp only [postI] at decided
        rw [refuted] at decided
        exact absurd decided Bool.false_ne_true

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.challenge_slot_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot.challenge_slot_of

end Assembly

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot
