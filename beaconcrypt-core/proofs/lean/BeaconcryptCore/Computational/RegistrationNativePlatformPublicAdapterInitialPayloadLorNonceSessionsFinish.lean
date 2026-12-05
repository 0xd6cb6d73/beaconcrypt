-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds
/-! The current Beacon Finish never issues a selected initial seal.

The nonce-reuse argument of the initial-payload bound needs to know which public callbacks can reach the selected CTX sealing oracle. The existing Finish bill (`StageFinishBounds.finish`) allows one private initial-key call per Finish, which is the selected opening. This module proves the sharper fact that this private call is never a seal: on every path of the literal corrected Finish (consumed and aborted owners, authentication failure, malformed responses, known, nonselected and selected material, every installer outcome) the number of selected seal requests is zero. All zero-private pieces reuse the existing bounds; only the selected opening branch is re-examined, through `SelectedOpen.client_seal_bound`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup)
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds (StagePrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds (FinishPrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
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

/-- A selected initial seal request of the dynamic CTX interface. -/
abbrev SealClass : AdaptiveCtxDynamicKnownKeys.Spec.Domain → Prop :=
  AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxQueryBounds.SourceSeal

/-- A selected initial seal request at the Stage compiler interface. -/
def StageSeal : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain → Prop
  | .inl _ => False
  | .inr query => SealClass query

instance instDecidableStageSeal : DecidablePred (StageSeal (n := n)) := fun query => by
  cases query <;> simp only [StageSeal] <;> infer_instance

/-- A selected initial seal request at the Finish embedding interface. -/
def FinishSeal : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK).Domain → Prop
  | .inr (.inr query) => StageSeal query
  | _ => False

instance instDecidableFinishSeal : DecidablePred (FinishSeal (n := n) (KemSK := KemSK)) := fun query => by
  rcases query with _ | (_ | _) <;> simp only [FinishSeal] <;> infer_instance

/-- Every selected seal request is a private initial-key request. -/
theorem seal_private (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (sealed : SealClass query) : IsPrivate query := by
  rcases query with ((coin | (hash | input)) | raw) | known <;>
    simp_all [AdaptiveCtxDynamicKnownBounds.TargetClass, AdaptiveCtxQueryBounds.SourceSeal, IsPrivate]

theorem stage_private (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain)
    (sealed : StageSeal query) : StagePrivate query := by
  cases query with
  | inl _ => exact sealed.elim
  | inr query => exact seal_private query sealed

theorem finish_private (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK).Domain)
    (sealed : FinishSeal query) : FinishPrivate query := by
  rcases query with _ | (_ | query)
  · exact sealed.elim
  · exact sealed.elim
  · exact stage_private query sealed

private theorem stage (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (budget : Nat) (bounded : work.IsQueryBoundP StageSeal budget) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage (KemSK := KemSK)) work).IsQueryBoundP FinishSeal budget := by
  apply RawCtxSourceOpen.simulate_bound _ StageSeal _ work budget bounded
  intro query
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage, isQueryBoundP_query_iff, FinishSeal]
  by_cases hit : StageSeal query <;> simp only [hit, ite_true, ite_false, true_implies, Nat.zero_lt_succ, false_implies]

private theorem ctx_program (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A) (budget : Nat)
    (bounded : work.IsQueryBoundP SealClass budget) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx (n := n)) work).IsQueryBoundP StageSeal budget := by
  apply RawCtxSourceOpen.simulate_bound _ SealClass _ work budget bounded
  intro query
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx, isQueryBoundP_query_iff, StageSeal]
  by_cases hit : SealClass query <;> simp only [hit, ite_true, ite_false, true_implies, Nat.zero_lt_succ, false_implies]

/-- The complete selected Beacon continuation (KDF charges, the selected opening and every installer outcome) issues no selected seal. -/
theorem selected (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected owner ready reference).run current).run env).IsQueryBoundP
      StageSeal 0 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected
  simp only [StateT.run_bind, StateT.run_lift, RegistrationBeaconMaterialRead.charge,
    StateT.run_modify, pure_bind]
  split_ifs
  all_goals
    simp only [StateT.run_pure, StateT.run_modify, pure_bind, StateT.run_bind, StateT.run_lift,
      bind_pure_comp, bind_map_left]
    apply (isQueryBoundP_bind
      (ctx_program _ 0 (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client_seal_bound _ _ _)) (m := 0) ?_).mono (by omega)
    intro result _
    exact (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.installed owner current _ result _).of_imp stage_private

/-- Every material choice of the Beacon completion issues no selected seal. -/
theorem branch (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch crypto writer selectedSlot knownKeys owner ready choice).run current).run env).IsQueryBoundP
      StageSeal 0 := by
  cases choice with
  | known output =>
    exact (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.chosen crypto writer owner current ready (.known output) env).of_imp stage_private
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, ite_eq_left same] using
        selected owner current ready reference env
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, ite_eq_right same,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.other]
      exact (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.chosen crypto writer owner current ready _ env).of_imp stage_private

private theorem environment (work : OracleComp (EnvEffects n) A) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (KemSK := KemSK)) work).IsQueryBoundP FinishSeal 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ _ 0 (isQueryBoundP_false _ 0)
  intro query
  exact stage _ 0 ((RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.effects (.inl query)).of_imp stage_private)

private theorem abort (owner current : SelectedOwner source) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformBeaconMaterialFrontend.abort
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (n := n) (KemSK := KemSK)) owner).run current).run env).IsQueryBoundP FinishSeal 0 := by
  simp only [RegistrationNativePlatformBeaconMaterialFrontend.abort, StateT.run, bind_apply, pure_apply, map_apply, lift_apply,
    Functor.map_map, bind_pure_comp, isQueryBoundP_map_iff]
  simpa only [simulateQ_spec_query] using environment
    ((EnvEffects n).query (.inr (.advanceOwner owner.worldOwner .aborted)) : OracleComp (EnvEffects n) Bool)

/-- The Beacon completion (one material request, then the chosen branch or abort) issues no selected seal. -/
theorem complete (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete (n := n) (KemSK := KemSK) crypto writer
      selectedSlot knownKeys owner ready).run current).run env).IsQueryBoundP FinishSeal 0 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete, StateT.run, bind_apply,
    lift_apply, map_apply, Functor.map_map, bind_map_left, Prod.map,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.demand]
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨by simp only [FinishSeal, not_false_eq_true, true_or], ?_⟩
  intro choice
  have zero : (if FinishSeal (n := n) (KemSK := KemSK) (.inr (.inl ready.reference)) then 0 - 1 else 0) = 0 :=
    ite_eq_right_iff.mpr (fun _ => rfl)
  rw [zero]
  cases choice with
  | none =>
    simpa only [seqRight_eq_bind, StateT.run, bind_apply, pure_apply, map_apply, bind_pure_comp,
      Functor.map_map, isQueryBoundP_map_iff, id_eq] using abort (n := n) (KemSK := KemSK) owner current env
  | some choice =>
    exact stage _ 0 (branch crypto writer selectedSlot knownKeys owner current ready choice env)

private theorem after (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (result : RustM (Option RegistrationBeaconReferenceRoot.Ready)) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after (n := n) (KemSK := KemSK) crypto writer
      selectedSlot knownKeys owner result).run current).run env).IsQueryBoundP FinishSeal 0 := by
  cases result with
  | fail error | div =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after,
      seqRight_eq_bind, StateT.run_map, StateT.run_bind, StateT.run_pure, bind_pure_comp, isQueryBoundP_map_iff] using
      abort (n := n) (KemSK := KemSK) owner current env
  | ok result => cases result with
    | none =>
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after,
        seqRight_eq_bind, StateT.run_map, StateT.run_bind, StateT.run_pure, bind_pure_comp, isQueryBoundP_map_iff] using
        abort (n := n) (KemSK := KemSK) owner current env
    | some ready => exact complete crypto writer selectedSlot knownKeys owner current ready env

/-- The complete literal corrected Finish issues no selected seal, including consumed or aborted owners, authentication failure and malformed or modified responses. -/
theorem finish (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish (n := n) setup wire selectedSlot knownKeys source packet).run owner).run env).IsQueryBoundP
      FinishSeal 0 := by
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
      apply (isQueryBoundP_bind
        ((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds.prepared setup packet owner env).of_imp finish_private)
        (m := 0) ?_).mono (by omega)
      rintro ⟨⟨result, current⟩, afterEnv⟩ _
      cases result with
      | fail error => exact after setup.source wire.frameWrite selectedSlot knownKeys owner current (.fail error) afterEnv
      | div => exact after setup.source wire.frameWrite selectedSlot knownKeys owner current .div afterEnv
      | ok outcome => cases outcome with
        | rejected => exact isQueryBoundP_pure _ _ _
        | finished ready => exact after setup.source wire.frameWrite selectedSlot knownKeys owner current (.ok ready) afterEnv

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.SealClass' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.SealClass

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.StageSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.StageSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.instDecidableStageSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.instDecidableStageSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.FinishSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.FinishSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.instDecidableFinishSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.instDecidableFinishSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.seal_private' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.seal_private

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.stage_private' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.stage_private

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.finish_private' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.finish_private

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.branch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.complete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.finish
