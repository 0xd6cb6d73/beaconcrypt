-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCasesRollback
/-! A fixed World gives every actual opaque derivation a deterministic reply. The receive look-ahead plan can therefore retain the exact eager request coordinates independently of mutable backend effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids

/-- The actual fixed-World reply retains known and opaque successor constructors separately, even if their rendered bytes coincide. -/
noncomputable def fixedStep (source : FixedHkdfSha512NoSaltSource) (world : CellService.World) :
    ChainH → ChainH × RatchetMaterial
  | (direction, .known chain) =>
      let output := productionStream source.crypto
        (RawCtxSelectedParentPrivatePatch.targetAddress (RawCtxSelectedQueryTrace.rootVector chain))
      ((direction, .known (RawCtxFreshChainCut.concreteChain (nextChain output))),
        RawCtxFreshChainCut.concreteMaterial (material output))
  | (direction, .lineage index) =>
      ((direction, .lineage (index + 1)), RawCtxFreshChainCut.concreteMaterial
        (material (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt source
          (world.start direction) (world.cells direction) index)))

/-- The same actual chainStep has exactly this reply in any fixed World, with no dependence on stop or mutable state. -/
theorem fixed_step_run (source : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (chain : ChainH) :
    simulateQ (CellService.impl source world stop + CellService.coins) (chainStep chain) =
      pure (fixedStep source world chain) := by
  rcases chain with ⟨direction, handle⟩
  cases handle <;> rfl

/-- Analysis of the literal receive continuations records every exact chain request and its original terminal phase. -/
noncomputable def receivePlan (source : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (effect : RawCtxChainReceive.Effect ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext) :
    List ChainH × RawCtxChainReceive.Effect ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext :=
  match effect with
  | .rejected _ _ => ([], effect)
  | .openRequested _ => ([], effect)
  | .kdfRequested pending =>
      let later := receivePlan source world
        (RawCtxChainReceive.normalResume pending (fixedStep source world pending.request))
      (pending.request :: later.1, later.2)
termination_by RawCtxChainReceive.effectRank effect
decreasing_by exact RawCtxChainReceive.normalResume_rank pending _

/-- The actual eager prefix has the same source KDF allowance, without any cache or initialization premise. -/
theorem plan_bound (source : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (effect : RawCtxChainReceive.Effect ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext) :
    (receivePlan source world effect).1.length ≤ RawCtxChainReceiveBounds.kdfCost effect := by
  generalize hdepth : RawCtxChainReceive.effectRank effect = depth
  induction depth using Nat.strong_induction_on generalizing effect with
  | h depth ih =>
    cases effect with
    | rejected entry context => simp [receivePlan, RawCtxChainReceiveBounds.kdfCost]
    | openRequested pending => simp [receivePlan, RawCtxChainReceiveBounds.kdfCost]
    | kdfRequested pending =>
      have tail := ih _ (hdepth ▸ RawCtxChainReceive.normalResume_rank pending
        (fixedStep source world pending.request)) _ rfl
      calc
        (receivePlan source world (.kdfRequested pending)).1.length =
            (receivePlan source world (RawCtxChainReceive.normalResume pending
              (fixedStep source world pending.request))).1.length + 1 := by rw [receivePlan]; rfl
        _ ≤ RawCtxChainReceiveBounds.kdfCost (RawCtxChainReceive.normalResume pending
              (fixedStep source world pending.request)) + 1 := Nat.add_le_add_right tail 1
        _ ≤ RawCtxChainReceiveBounds.kdfCost (.kdfRequested pending) :=
          RawCtxChainReceiveBounds.resume_cost pending (fixedStep source world pending.request)

/-- The plan ends at the original rejection or opening phase; no KDF phase is hidden in its suffix. -/
theorem plan_terminal (source : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (effect : RawCtxChainReceive.Effect ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext) :
    (∃ kernel context, (receivePlan source world effect).2 = .rejected kernel context) ∨
      ∃ pending, (receivePlan source world effect).2 = .openRequested pending := by
  generalize hdepth : RawCtxChainReceive.effectRank effect = depth
  induction depth using Nat.strong_induction_on generalizing effect with
  | h depth ih =>
    cases effect with
    | rejected entry context => exact .inl ⟨entry, context, by rw [receivePlan]⟩
    | openRequested pending => exact .inr ⟨pending, by rw [receivePlan]⟩
    | kdfRequested pending =>
      have tail := ih _ (hdepth ▸ RawCtxChainReceive.normalResume_rank pending
        (fixedStep source world pending.request)) _ rfl
      simpa only [receivePlan] using tail

/-- Consecutive opaque requests retain their direction and absolute eager positions. -/
def eagerRequests (direction : Direction) (index count : Nat) : List ChainH :=
  match count with
  | 0 => []
  | count + 1 => (direction, .lineage index) :: eagerRequests direction (index + 1) count

/-- Every actual opaque look-ahead continuation requests precisely consecutive positions of the same eager lineage. -/
theorem plan_eager (source : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (effect : RawCtxChainReceive.Effect ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext)
    (direction : Direction) (index : Nat)
    (requested : ∀ pending, effect = .kdfRequested pending → pending.request = (direction, .lineage index)) :
    (receivePlan source world effect).1 = eagerRequests direction index (receivePlan source world effect).1.length := by
  generalize hdepth : RawCtxChainReceive.effectRank effect = depth
  induction depth using Nat.strong_induction_on generalizing effect index with
  | h depth ih =>
    cases effect with
    | rejected entry context => rw [receivePlan]; rfl
    | openRequested pending => rw [receivePlan]; rfl
    | kdfRequested pending =>
      have here := requested pending rfl
      have nextRequested : ∀ next,
          RawCtxChainReceive.normalResume pending (fixedStep source world pending.request) = .kdfRequested next →
          next.request = (direction, .lineage (index + 1)) := by
        intro next observed
        have actual := (resume_fields pending (fixedStep source world pending.request)).2
        rw [observed] at actual
        simpa only [here, fixedStep] using actual
      have tail := ih _ (hdepth ▸ RawCtxChainReceive.normalResume_rank pending
        (fixedStep source world pending.request)) _ (index + 1) nextRequested rfl
      rw [receivePlan]
      change pending.request :: (receivePlan source world (RawCtxChainReceive.normalResume pending
        (fixedStep source world pending.request))).1 =
          (direction, .lineage index) :: eagerRequests direction (index + 1)
            (receivePlan source world (RawCtxChainReceive.normalResume pending
              (fixedStep source world pending.request))).1.length
      rw [here]
      simpa only [here] using congrArg (List.cons (direction, .lineage index)) tail

/-- Every actual receive has at most 51 eager derivations, an original terminal callback, and exact consecutive coordinates whenever its input receive chain is opaque. -/
theorem receive_plan (source : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (kernel : KernelH) (target : U64) (context : RawCtxWholeOwner.OpenContext) :
    (receivePlan source world (RawCtxChainReceive.normalBegin kernel target context)).1.length ≤ 51 ∧
    ((∃ entry savedContext, (receivePlan source world (RawCtxChainReceive.normalBegin kernel target context)).2 =
      .rejected entry savedContext) ∨
      ∃ pending, (receivePlan source world (RawCtxChainReceive.normalBegin kernel target context)).2 = .openRequested pending) ∧
    ∀ direction index, kernel.receive_chain = (direction, .lineage index) →
      (receivePlan source world (RawCtxChainReceive.normalBegin kernel target context)).1 =
        eagerRequests direction index
          (receivePlan source world (RawCtxChainReceive.normalBegin kernel target context)).1.length := by
  refine ⟨(plan_bound source world _).trans (RawCtxChainReceiveBounds.begin_cost kernel target context),
    plan_terminal source world _, ?_⟩
  intro direction index chain
  apply plan_eager source world _ direction index
  intro pending observed
  have actual := (begin_fields kernel target context).2
  rw [observed] at actual
  exact actual.trans chain

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.fixedStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.fixedStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.fixed_step_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.fixed_step_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.receivePlan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.receivePlan

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.plan_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.plan_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.plan_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.plan_terminal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.eagerRequests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.eagerRequests

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.plan_eager' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.plan_eager

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.receive_plan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.receive_plan
