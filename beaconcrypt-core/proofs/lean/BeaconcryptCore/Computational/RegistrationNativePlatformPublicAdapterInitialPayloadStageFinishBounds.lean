-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish
/-! The current response authentication and reference preparation retain all source failures before at most one initial selected opening. Terminal consumption, abort and installation are part of this actual query bill. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup)
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds (StagePrivate)
variable {n : Nat} {ι KemSK Auxiliary A : Type} {base : OracleSpec ι} {source : RegistrationNativeMldsa.Source}

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl

def FinishPrivate : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK).Domain → Prop
  | .inr (.inr query) => StagePrivate query
  | _ => False

instance : DecidablePred (FinishPrivate (n := n) (KemSK := KemSK)) := fun query => by
  rcases query with _ | (_ | _) <;> simp only [FinishPrivate] <;> infer_instance

/-- The literal Stage embedding preserves every selected-private query allowance. -/
theorem stage (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (budget : Nat) (bounded : work.IsQueryBoundP StagePrivate budget) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage (KemSK := KemSK)) work).IsQueryBoundP FinishPrivate budget := by
  apply RawCtxSourceOpen.simulate_bound _ StagePrivate _ work budget bounded
  intro query
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage, isQueryBoundP_query_iff, FinishPrivate]
  by_cases hit : StagePrivate query <;> simp only [hit, ite_true, ite_false, true_implies, Nat.zero_lt_succ, false_implies]

private theorem environment (work : OracleComp (EnvEffects n) A) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (KemSK := KemSK)) work).IsQueryBoundP FinishPrivate 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ _ 0 (isQueryBoundP_false _ 0)
  intro query
  exact stage _ 0 (RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.effects (.inl query))

private theorem abort (owner current : SelectedOwner source) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformBeaconMaterialFrontend.abort
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (n := n) (KemSK := KemSK)) owner).run current).run env).IsQueryBoundP FinishPrivate 0 := by
  simp only [RegistrationNativePlatformBeaconMaterialFrontend.abort, StateT.run, bind_apply, pure_apply, map_apply, lift_apply,
    Functor.map_map, bind_pure_comp, isQueryBoundP_map_iff]
  simpa only [simulateQ_spec_query] using environment
    ((EnvEffects n).query (.inr (.advanceOwner owner.worldOwner .aborted)) : OracleComp (EnvEffects n) Bool)

/-- Literal authenticated preparation cannot call a selected initial-key primitive. -/
theorem prepared (setup : Setup base KemSK) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prepared (n := n) setup source packet).run owner).run env).IsQueryBoundP FinishPrivate 0 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prepared, StateT.run]
  rw [← QueryImpl.simulateQ_compose]
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ _ 0 (isQueryBoundP_false _ 0)
  intro query
  rcases query with message | ((message | common) | kem) <;>
    simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.compilePrefix,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prefixEmbedding,
      simulateQ_spec_query, simulateQ_pure, isQueryBoundP_query_iff, FinishPrivate, false_implies, isQueryBoundP_pure]

/-- Actual completion makes one material request and at most one selected opening, preserving missing material and every installer result. -/
theorem complete (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete (n := n) (KemSK := KemSK) crypto writer
      selectedSlot knownKeys owner ready).run current).run env).IsQueryBoundP FinishPrivate 1 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete, StateT.run, bind_apply,
    lift_apply, map_apply, Functor.map_map, bind_map_left, Prod.map,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.demand]
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨by simp only [FinishPrivate, not_false_eq_true, true_or], ?_⟩
  intro choice
  cases choice with
  | none =>
    simpa only [seqRight_eq_bind, StateT.run, bind_apply, pure_apply, map_apply, bind_pure_comp,
      Functor.map_map, isQueryBoundP_map_iff, id_eq] using
      (abort (n := n) (KemSK := KemSK) owner current env).mono (by omega)
  | some choice =>
    exact stage _ 1 (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.branch crypto writer selectedSlot knownKeys owner current ready choice env)

private theorem after (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (result : RustM (Option RegistrationBeaconReferenceRoot.Ready)) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after (n := n) (KemSK := KemSK) crypto writer
      selectedSlot knownKeys owner result).run current).run env).IsQueryBoundP FinishPrivate 1 := by
  cases result with
  | fail error | div =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after,
      seqRight_eq_bind, StateT.run_map, StateT.run_bind, StateT.run_pure, bind_pure_comp, isQueryBoundP_map_iff] using
      (abort (n := n) (KemSK := KemSK) owner current env).mono (by omega)
  | ok result => cases result with
    | none =>
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after,
        seqRight_eq_bind, StateT.run_map, StateT.run_bind, StateT.run_pure, bind_pure_comp, isQueryBoundP_map_iff] using
        (abort (n := n) (KemSK := KemSK) owner current env).mono (by omega)
    | some ready => exact complete crypto writer selectedSlot knownKeys owner current ready env

/-- Complete literal corrected Finish has at most one private initial-key call, including consumed/aborted owners, authentication failure and malformed or modified responses. -/
theorem finish (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish (n := n) setup wire selectedSlot knownKeys source packet).run owner).run env).IsQueryBoundP FinishPrivate 1 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases phase : owner.phase with
  | fresh | freshWithCoins _ | established _ | aborted _ => exact isQueryBoundP_pure _ _ _
  | initSent pending previous =>
    dsimp only
    cases pending.aborted_state with
    | fail error | div => exact isQueryBoundP_pure _ _ _
    | ok aborted =>
      simp only [StateT.run_bind]
      apply (isQueryBoundP_bind (prepared setup packet owner env) (m := 1) ?_).mono (by omega)
      rintro ⟨⟨result, current⟩, afterEnv⟩ _
      cases result with
      | fail error => exact after setup.source wire.frameWrite selectedSlot knownKeys owner current (.fail error) afterEnv
      | div => exact after setup.source wire.frameWrite selectedSlot knownKeys owner current .div afterEnv
      | ok outcome => cases outcome with
        | rejected => exact isQueryBoundP_pure _ _ _
        | finished ready => exact after setup.source wire.frameWrite selectedSlot knownKeys owner current (.ok ready) afterEnv

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds.stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds.stage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds.prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds.prepared

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds.complete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds.finish
