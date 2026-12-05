-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds
/-! The literal corrected Finish consumes no sealing plaintext. Its selected raw opening and all authenticated preparation, abort and installation branches retain the source Slice-size certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFinish
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup)
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase (Sized)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage (StageSized stage_free_sized ctx_program)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds (FinishPrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds (StagePrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
open AdaptiveCtxDynamicKnownBounds (PlaintextCost)
variable {n : Nat} {I KemSK Auxiliary A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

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


def FinishSized (maximum : Nat) : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK).Domain → Prop
  | .inr (.inr query) => StageSized maximum query
  | _ => True

private theorem finish_free_sized (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK) A)
    (free : work.IsQueryBoundP FinishPrivate 0) : work.AllQueriesSatisfy (FinishSized Usize.max) := by
  classical
  have absent : work.AllQueriesSatisfy (fun query => ¬ FinishPrivate query) :=
    (isQueryBoundP_zero_iff work _).mp (by simpa only [not_not] using free)
  apply absent.mono
  intro query noPrivate
  rcases query with preparation | demand | query
  · trivial
  · trivial
  · cases query with
    | inl effect => trivial
    | inr query =>
      rcases query with ((coin | (hash | input)) | raw) | known <;>
        simp_all [FinishSized, FinishPrivate, StageSized, StagePrivate, Sized, PlaintextCost,
          AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost, IsPrivate]

private theorem stage (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (bounded : work.AllQueriesSatisfy (StageSized Usize.max)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage (KemSK := KemSK)) work).AllQueriesSatisfy (FinishSized Usize.max) := by
  apply RegistrationNativePlaintextPredicates.simulate_queries _ _ _ work bounded
  intro query fits
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage, AllQueriesSatisfy,
    isQueryBound_query_iff, FinishSized] using fits

private theorem environment (work : OracleComp (EnvEffects n) A) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (KemSK := KemSK)) work).AllQueriesSatisfy (FinishSized Usize.max) :=
by
  apply RegistrationNativePlaintextPredicates.simulate_queries _ (fun _ => True) _ work ?_ ?_
  · induction work using OracleComp.inductionOn with
    | pure value => trivial
    | query_bind query next ih => exact ⟨trivial, ih⟩
  · intro query _
    exact stage _ (stage_free_sized _ Usize.max
      (RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.effects (.inl query)))

private theorem opening (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (nonce : CtxRomAuth.CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed).AllQueriesSatisfy (Sized Usize.max) := by
  have absent : (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed).AllQueriesSatisfy
      (fun query => ¬ AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxQueryBounds.SourceSeal query) :=
    (isQueryBoundP_zero_iff _ _).mp (by simpa only [not_not] using
      RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client_seal_bound descriptor nonce seed)
  apply absent.mono
  intro query unsealed
  rcases query with ((coin | (hash | input)) | raw) | known <;>
    simp_all [Sized, PlaintextCost, AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost,
      AdaptiveCtxDynamicKnownBounds.TargetClass, AdaptiveCtxQueryBounds.SourceSeal]

private theorem beacon_selected (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected owner ready reference).run current).run env).AllQueriesSatisfy (StageSized Usize.max) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected
  simp only [StateT.run_bind, StateT.run_lift, RegistrationBeaconMaterialRead.charge,
    StateT.run_modify, pure_bind]
  split_ifs
  all_goals
    simp only [StateT.run_pure, StateT.run_modify, pure_bind, StateT.run_bind, StateT.run_lift,
      bind_pure_comp, bind_map_left]
    apply allQueriesSatisfy_bind (ctx_program _ (opening _ _ _))
    intro result
    exact stage_free_sized _ Usize.max (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.installed owner current _ result _)

private theorem beacon_branch (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch crypto writer selectedSlot knownKeys owner ready choice).run current).run env).AllQueriesSatisfy (StageSized Usize.max) := by
  cases choice with
  | known output => exact stage_free_sized _ Usize.max (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.chosen crypto writer owner current ready (.known output) env)
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, ite_eq_left same] using
        beacon_selected owner current ready reference env
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, ite_eq_right same,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.other]
      exact stage_free_sized _ Usize.max (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.chosen crypto writer owner current ready _ env)

private theorem abort (owner current : SelectedOwner source) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformBeaconMaterialFrontend.abort
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (n := n) (KemSK := KemSK)) owner).run current).run env).AllQueriesSatisfy (FinishSized (n := n) (KemSK := KemSK) Usize.max) := by
  simp only [RegistrationNativePlatformBeaconMaterialFrontend.abort, StateT.run, bind_apply, pure_apply, map_apply, lift_apply,
    Functor.map_map, bind_pure_comp, AllQueriesSatisfy, isQueryBound_map_iff]
  simpa only [simulateQ_spec_query, AllQueriesSatisfy] using environment
    ((EnvEffects n).query (.inr (.advanceOwner owner.worldOwner .aborted)) : OracleComp (EnvEffects n) Bool)


private theorem prepared (setup : Setup base KemSK) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prepared (n := n) setup source packet).run owner).run env).AllQueriesSatisfy
      (FinishSized Usize.max) :=
  finish_free_sized _ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds.prepared setup packet owner env)

private theorem complete (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete (n := n) (KemSK := KemSK) crypto writer
      selectedSlot knownKeys owner ready).run current).run env).AllQueriesSatisfy (FinishSized (n := n) (KemSK := KemSK) Usize.max) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete, StateT.run, bind_apply,
    lift_apply, map_apply, Functor.map_map, bind_map_left, Prod.map,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.demand]
  rw [allQueriesSatisfy_query_bind_iff]
  refine ⟨trivial, ?_⟩
  intro choice
  cases choice with
  | none =>
    simpa only [seqRight_eq_bind, StateT.run, bind_apply, pure_apply, map_apply, bind_pure_comp,
      Functor.map_map, AllQueriesSatisfy, isQueryBound_map_iff, id_eq] using
      abort (n := n) (KemSK := KemSK) owner current env
  | some choice =>
    exact stage _ (beacon_branch crypto writer selectedSlot knownKeys owner current ready choice env)

private theorem after (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (result : RustM (Option RegistrationBeaconReferenceRoot.Ready)) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after (n := n) (KemSK := KemSK) crypto writer
      selectedSlot knownKeys owner result).run current).run env).AllQueriesSatisfy (FinishSized (n := n) (KemSK := KemSK) Usize.max) := by
  cases result with
  | fail error | div =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after,
      seqRight_eq_bind, StateT.run_map, StateT.run_bind, StateT.run_pure, bind_pure_comp, AllQueriesSatisfy, isQueryBound_map_iff] using
      abort (n := n) (KemSK := KemSK) owner current env
  | ok result => cases result with
    | none =>
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after,
        seqRight_eq_bind, StateT.run_map, StateT.run_bind, StateT.run_pure, bind_pure_comp, AllQueriesSatisfy, isQueryBound_map_iff] using
        abort (n := n) (KemSK := KemSK) owner current env
    | some ready => exact complete crypto writer selectedSlot knownKeys owner current ready env

/-- Complete literal corrected Finish has at most one private initial-key call, including consumed/aborted owners, authentication failure and malformed or modified responses. -/
theorem finish (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish (n := n) setup wire selectedSlot knownKeys source packet).run owner).run env).AllQueriesSatisfy (FinishSized (n := n) (KemSK := KemSK) Usize.max) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases phase : owner.phase with
  | fresh | freshWithCoins _ | established _ | aborted _ => trivial
  | initSent pending previous =>
    dsimp only
    cases pending.aborted_state with
    | fail error | div => trivial
    | ok aborted =>
      simp only [StateT.run_bind]
      apply allQueriesSatisfy_bind (prepared setup packet owner env)
      rintro ⟨⟨result, current⟩, afterEnv⟩
      cases result with
      | fail error => exact after setup.source wire.frameWrite selectedSlot knownKeys owner current (.fail error) afterEnv
      | div => exact after setup.source wire.frameWrite selectedSlot knownKeys owner current .div afterEnv
      | ok outcome => cases outcome with
        | rejected => trivial
        | finished ready => exact after setup.source wire.frameWrite selectedSlot knownKeys owner current (.ok ready) afterEnv

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFinish.FinishSized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFinish.FinishSized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFinish.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFinish.finish
