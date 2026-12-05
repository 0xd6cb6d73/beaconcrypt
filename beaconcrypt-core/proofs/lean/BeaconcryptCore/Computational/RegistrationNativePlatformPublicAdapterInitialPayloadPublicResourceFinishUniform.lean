-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPreparedUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish
/-! Complete corrected Finish retains its original agreement primitive sampler bill plus genuine material cache and conservative owner seed allowances. Every consumed-owner, malformed-packet, authentication, opening and native failure path remains literal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishUniform
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup)
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPrefixUniform (bill)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPreparedUniform (stage)
open PqxdhRecordLiftInterface (effectKind)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_bind weighted_mono)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform (effectBill)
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

variable (qSign qKem : Nat)

private theorem environment (work : OracleComp (EnvEffects n) A) (cap : Nat)
    (bounded : Weighted effectBill work cap) :
    Weighted (bill (n := n) (KemSK := KemSK) qSign qKem)
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (KemSK := KemSK)) work) cap := by
  change Weighted _ (simulateQ ((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage (KemSK := KemSK)) ∘ₛ
    RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment) work) cap
  rw [QueryImpl.simulateQ_compose]
  exact stage qSign qKem _ cap (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform.environment work cap bounded)

private theorem abort (owner current : SelectedOwner source) (env : EnvState Auxiliary) :
    Weighted (bill (n := n) (KemSK := KemSK) qSign qKem)
      (((RegistrationNativePlatformBeaconMaterialFrontend.abort
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (n := n) (KemSK := KemSK)) owner).run current).run env) 64 := by
  simp only [RegistrationNativePlatformBeaconMaterialFrontend.abort, StateT.run, bind_apply, pure_apply, map_apply, lift_apply,
    Functor.map_map, bind_pure_comp, Weighted, isQueryBound_map_iff]
  simpa only [simulateQ_spec_query, Weighted] using environment qSign qKem
    ((EnvEffects n).query (.inr (.advanceOwner owner.worldOwner .aborted)) : OracleComp (EnvEffects n) Bool) 64
    (RegistrationNativeWeightedContext.query_bound effectBill (.inr (.advanceOwner owner.worldOwner .aborted)))

/-- Actual completion retains its full108-byte dictionary allowance and128-byte conservative installation envelope on every native path. -/
theorem complete (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready) (env : EnvState Auxiliary) :
    Weighted (bill (n := n) (KemSK := KemSK) qSign qKem)
      (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete (n := n) (KemSK := KemSK) crypto writer
        selectedSlot knownKeys owner ready).run current).run env) 236 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete, StateT.run, bind_apply,
    lift_apply, map_apply, Functor.map_map, bind_map_left, Prod.map,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.demand]
  rw [Weighted, isQueryBound_query_bind_iff]
  refine ⟨by simp [bill, RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.bill], ?_⟩
  intro choice
  cases choice with
  | none =>
    simpa only [bill, RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.bill,
      seqRight_eq_bind, StateT.run, bind_apply, pure_apply, map_apply, bind_pure_comp,
      Functor.map_map, Weighted, isQueryBound_map_iff, id_eq] using
      weighted_mono _ _ 64 128 (abort (n := n) (KemSK := KemSK) qSign qKem owner current env) (by omega)
  | some choice =>
    simpa only [bill, RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.bill, StateT.run, id_eq, Weighted] using
      stage (KemSK := KemSK) qSign qKem _ 128
        (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform.branch crypto writer selectedSlot knownKeys owner current ready choice env)

private theorem after (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (result : RustM (Option RegistrationBeaconReferenceRoot.Ready)) (env : EnvState Auxiliary) :
    Weighted (bill (n := n) (KemSK := KemSK) qSign qKem)
      (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after (n := n) (KemSK := KemSK) crypto writer
        selectedSlot knownKeys owner result).run current).run env) 236 := by
  cases result with
  | fail error | div =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after,
      seqRight_eq_bind, StateT.run_map, StateT.run_bind, StateT.run_pure, bind_pure_comp, Weighted, isQueryBound_map_iff] using
      weighted_mono _ _ 64 236 (abort (n := n) (KemSK := KemSK) qSign qKem owner current env) (by omega)
  | ok result => cases result with
    | none =>
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after,
        seqRight_eq_bind, StateT.run_map, StateT.run_bind, StateT.run_pure, bind_pure_comp, Weighted, isQueryBound_map_iff] using
        weighted_mono _ _ 64 236 (abort (n := n) (KemSK := KemSK) qSign qKem owner current env) (by omega)
    | some ready => exact complete qSign qKem crypto writer selectedSlot knownKeys owner current ready env

/-- Complete literal corrected Finish has its original twelve primitive sampler calls and explicit dictionary/seed bill, including all source rejection and failure paths. -/
theorem finish (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState Auxiliary) :
    Weighted (bill (n := n) (KemSK := KemSK) qSign qKem)
      (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish (n := n) setup wire selectedSlot knownKeys source packet).run owner).run env)
      (12 * qKem + 236) := by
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
      apply weighted_bind _ _ _ (12 * qKem) 236
        (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishPreparedUniform.prepared setup source qSign qKem packet owner env)
      rintro ⟨⟨result, current⟩, afterEnv⟩
      cases result with
      | fail error => exact after qSign qKem setup.source wire.frameWrite selectedSlot knownKeys owner current (.fail error) afterEnv
      | div => exact after qSign qKem setup.source wire.frameWrite selectedSlot knownKeys owner current .div afterEnv
      | ok outcome => cases outcome with
        | rejected => trivial
        | finished ready => exact after qSign qKem setup.source wire.frameWrite selectedSlot knownKeys owner current (.ok ready) afterEnv

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishUniform.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishUniform.complete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishUniform.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceFinishUniform.finish
