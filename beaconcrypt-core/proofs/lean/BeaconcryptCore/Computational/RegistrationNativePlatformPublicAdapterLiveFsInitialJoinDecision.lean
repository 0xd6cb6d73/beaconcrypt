-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoinWitness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoinFresh
/-! The original initial byte decision retains structural eligibility, the same captured root and the complete world-side root, both-lineage and selected-key freshness gates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsInitialTag
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService
open RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource (initialBlocks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness (known RecordFresh)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open PqxdhSecretInputKdf (RootOutput)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

open Classical in
/-- At the actual root token, the byte gate is original structural eligibility and all original blocked bytes. -/
theorem initial_eligible_source (crypto : FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (root : RootOutput) (before : StateGI Handle source KemSK)
    (captured : capturedRoot before = some .root) :
    byteEligible crypto wire budget (projCI (realize crypto (ofRoot crypto root)) before) =
      (eligibleH crypto wire budget before &&
        decide (RawCtxLiveLineage.FreshValues
          (initialBlocks crypto (RawCtxFreshChainCut.concreteChain root)) (known [] before.core.history))) := by
  rw [← mapStateGI_realize]
  unfold byteEligible byteWitness eligibleH
  rw [initial_j_map, initial_witness_map]
  cases actual : witnessH crypto wire budget before with
  | none => simp
  | some held =>
    have origin := initial_witness_captured crypto wire budget before held actual
    have same : held.root = .root := Option.some.inj (origin.symm.trans captured)
    simp [mapWitnessI, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.InitialFresh,
      ← structFreshH_source, sourceWitnessH, StructFreshH, publicWitnessH,
      mapStateGI, mapClientG, RecordFresh, same, realize, ofRoot, Bool.and_assoc]

/-- Composing root maps retains every unchanged initial client and dispatch field. -/
theorem initial_state_map_comp {A B C : Type} (f : A → B) (g : B → C)
    (before : StateGI A source KemSK) :
    mapStateGI g (mapStateGI f before) = mapStateGI (g ∘ f) before := by
  have roots_comp (roots : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Roots A) :
      mapRootsG g (mapRootsG f roots) = mapRootsG (g ∘ f) roots := by
    funext owner
    simp only [mapRootsG, Option.map_map, Function.comp_def]
    rfl
  simp only [mapStateGI, mapClientG, mapInfoG, mapSnapshotG,
    mapDispatchGI, mapViewG, roots_comp, Option.map_map, List.map_map, Function.comp_def]
  rfl

/-- Root realization preserves the original selected session test, including all refused decoder cases. -/
theorem initial_byte_session {A : Type} (f : A → ratchet.RatchetChain)
    (crypto : FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (before : StateGI A source KemSK) :
    (∃ held, byteWitness crypto wire budget (projCI f before) = some held ∧ held.session = target) ↔
      ∃ held, witnessH crypto wire budget before = some held ∧ held.session = target := by
  rw [← mapStateGI_realize]
  unfold byteWitness
  rw [initial_witness_map]
  cases actual : witnessH crypto wire budget before <;> simp [mapWitnessI]

variable {n : Nat} {P E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]

/-- The byte decision reads the same complete rendered initial client after observer erasure. -/
theorem initial_byte_projection (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (root : RootOutput) (before : ClientStateOI n source P KemSK) :
    projCI Prod.fst (projectInitialO cfg root before).1 =
      projCI (realize cfg.setup.source (ofRoot cfg.setup.source root)) (eraseInitialO before).1 := by
  simp_rw [← mapStateGI_realize]
  change mapStateGI Prod.fst (mapStateGI (realizeRootO cfg.setup.source root) before.1) =
    mapStateGI (realize cfg.setup.source (ofRoot cfg.setup.source root)) (mapStateGI Prod.fst before.1)
  rw [initial_state_map_comp, initial_state_map_comp]
  rfl

open Classical in
/-- The original byte decision and private-index test are exactly the full initial keyed world event. -/
theorem decisionI_source {Value : Type}
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool)
    (N : Nat) (index : Fin N) (root : RootOutput) (point : Value × ClientStateOI n source P KemSK)
    (valid : InitialInvOI cfg.setup.hmac index.val point.2) :
    (byteDecision cfg.setup.source wire budget target winning guess bit point.1
        (projCI Prod.fst (projectInitialO cfg root point.2).1) &&
      decide (indexOfI N (Prod.map id (projectInitialO cfg root) point) = some index)) =
      eventK cfg.setup.source (ofRoot cfg.setup.source root)
        (okI cfg.setup.source wire budget target winning guess bit) spanI candsI tposI
        (Prod.map id eraseInitialO point) := by
  simp only [initial_index_root_iff cfg N index root point valid]
  by_cases captured : capturedRoot (eraseInitialO point.2).1 = some .root
  · rw [initial_byte_projection]
    unfold byteDecision
    rw [initial_eligible_source cfg.setup.source wire budget root _ captured]
    simp only [initial_fresh_world, initial_byte_session]
    simp only [okI, eligibleCorrectH, eventK,
      RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event,
      keyFree, tposI, spanI, candsI, captured, ofRoot, projCI,
      RegistrationNativePlatformPublicAdapterLiveFsHandleClient.projC,
      Prod.map_fst, Prod.map_snd, decide_true, Bool.and_true]
    have algebra (flag eligible correct session left right winning : Bool) :
        (!flag && ((if winning then eligible && (left && right) && correct
          else eligible && (left && right)) && session)) =
        (((!flag && (if winning then eligible && correct else eligible) && session) && left) && right) := by
      cases winning <;> simp [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
    exact algebra _ _ _ _ _ _ _
  · simp [captured, eventK, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, okI]

#guard_full_output_values initial_eligible_source includes [initial_witness_map, initial_j_map, initial_witness_captured]
#guard_full_output_values initial_state_map_comp includes [Option.map_map, List.map_map]
#guard_full_output_values initial_byte_session includes [initial_witness_map]
#guard_full_output_values initial_byte_projection includes [initial_state_map_comp]
#guard_full_output_values decisionI_source includes [initial_index_root_iff, initial_eligible_source, initial_fresh_world, initial_byte_session, initial_byte_projection]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_eligible_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_eligible_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_state_map_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_state_map_comp
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_byte_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_byte_session
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_byte_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_byte_projection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.decisionI_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.decisionI_source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
