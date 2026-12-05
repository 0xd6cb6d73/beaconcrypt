-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish
/-! The full actual initial Finish uses at most four public hashes: two for its literal moved authentication/agreement prefix and two for the actual opening/installation continuation. Selected raw attempts are separately billed. Owner lookup, malformed responses, Rust failure/divergence and all abort/install paths remain present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishHash
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup)
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixHash (FinishHash stage)
open PqxdhRecordLiftInterface (effectKind)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash (ServerHash)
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

private theorem environment (work : OracleComp (EnvEffects n) A)
    (bounded : work.IsQueryBoundP (fun query => effectKind query = .hash) 0) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (KemSK := KemSK)) work).IsQueryBoundP (FinishHash n KemSK) 0 := by
  change (simulateQ ((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage (KemSK := KemSK)) ∘ₛ
    RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment) work).IsQueryBoundP _ _
  rw [QueryImpl.simulateQ_compose]
  exact stage _ 0 (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash.environment work 0 bounded)

private theorem abort (owner current : SelectedOwner source) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformBeaconMaterialFrontend.abort
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (n := n) (KemSK := KemSK)) owner).run current).run env).IsQueryBoundP (FinishHash n KemSK) 0 := by
  simp only [RegistrationNativePlatformBeaconMaterialFrontend.abort, StateT.run, bind_apply, pure_apply, map_apply, lift_apply,
    Functor.map_map, bind_pure_comp, isQueryBoundP_map_iff]
  simpa only [simulateQ_spec_query] using environment
    ((EnvEffects n).query (.inr (.advanceOwner owner.worldOwner .aborted)) : OracleComp (EnvEffects n) Bool)
    (by simp [isQueryBoundP_query_iff, effectKind])

/-- Actual completion retains all material and owner outcomes within its two-hash source allowance. -/
theorem complete (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete (n := n) (KemSK := KemSK) crypto writer
      selectedSlot knownKeys owner ready).run current).run env).IsQueryBoundP (FinishHash n KemSK) 2 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete, StateT.run, bind_apply,
    lift_apply, map_apply, Functor.map_map, bind_map_left, Prod.map,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.demand]
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨by simp only [FinishHash, ServerHash, not_false_eq_true, true_or], ?_⟩
  intro choice
  cases choice with
  | none =>
    simpa only [seqRight_eq_bind, StateT.run, bind_apply, pure_apply, map_apply, bind_pure_comp,
      Functor.map_map, isQueryBoundP_map_iff, id_eq] using
      (abort (n := n) (KemSK := KemSK) owner current env).mono (by omega)
  | some choice =>
    simpa only [FinishHash, ServerHash, ite_false, StateT.run, id_eq] using
      stage (KemSK := KemSK) _ 2 (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash.branch crypto writer selectedSlot knownKeys owner current ready choice env)

private theorem after (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (result : RustM (Option RegistrationBeaconReferenceRoot.Ready)) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after (n := n) (KemSK := KemSK) crypto writer
      selectedSlot knownKeys owner result).run current).run env).IsQueryBoundP (FinishHash n KemSK) 2 := by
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

/-- Complete literal corrected Finish has at most four public hashes, including consumed/aborted owners, authentication failure and malformed or modified responses. -/
theorem finish (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish (n := n) setup wire selectedSlot knownKeys source packet).run owner).run env).IsQueryBoundP (FinishHash n KemSK) 4 := by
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
      apply (isQueryBoundP_bind (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixHash.prepared setup source packet owner env) (m := 2) ?_).mono (by omega)
      rintro ⟨⟨result, current⟩, afterEnv⟩ _
      cases result with
      | fail error => exact after setup.source wire.frameWrite selectedSlot knownKeys owner current (.fail error) afterEnv
      | div => exact after setup.source wire.frameWrite selectedSlot knownKeys owner current .div afterEnv
      | ok outcome => cases outcome with
        | rejected => exact isQueryBoundP_pure _ _ _
        | finished ready => exact after setup.source wire.frameWrite selectedSlot knownKeys owner current (.ok ready) afterEnv

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishHash.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishHash.complete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishHash.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishHash.finish
