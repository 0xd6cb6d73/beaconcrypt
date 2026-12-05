-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds
/-! The ordinary sentinel slot n is outside every actual reference.slot : Fin n. Complete current Server publication and corrected Beacon Finish therefore retain their literal known/other source branches and issue no selected initial CTX seal/open call. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds
open BeaconcryptCore.Refinement
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice Reference)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds (StagePrivate)
variable {n : Nat} {P E A Auxiliary : Type}

private theorem reference_ne (reference : Reference n) : reference.slot.val ≠ n := Nat.ne_of_lt reference.slot.isLt

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

section Server
variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

noncomputable def ordinaryServer (knownKeys : Nat → CtxRomAuth.CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial) : Choice n →
    StateT (PublicState P) (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n))
      (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8)))
  | .known output => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.known source view failure allocation erased helper sign writer control initial output
  | .hidden reference => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.other source view failure allocation erased helper sign writer control initial reference (knownKeys reference.slot.val)

/-- Every actual reference lies below the ordinary sentinel n, so the complete Server compiler always uses its literal known/other branch. -/
theorem server_branch (knownKeys : Nat → CtxRomAuth.CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (choice : Choice n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch source view failure allocation erased helper sign writer n knownKeys control initial placeholder choice =
      some <$> ordinaryServer source view failure allocation erased helper sign writer knownKeys control initial choice := by
  cases choice with
  | known output => rfl
  | hidden reference => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_right (reference_ne reference), ordinaryServer]

/-- The complete ordinary Server publication/install source spends zero selected initial-key calls, preserving every native outcome. -/
theorem server_private_zero (knownKeys : Nat → CtxRomAuth.CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (choice : Choice n) (before : PublicState P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch source view failure allocation erased helper sign writer n knownKeys control initial placeholder choice).run before).IsQueryBoundP StagePrivate 0 := by
  cases choice with
  | known output =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, StateT.run_map, isQueryBoundP_map_iff]
    exact RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.lower _ before
  | hidden reference =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_right (reference_ne reference), StateT.run_map, isQueryBoundP_map_iff]
    exact RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.lower _ before

/-- The ordinary source dispatcher preserves the earlier private stop coordinate exactly because every actual branch is a literal Some native result. -/
theorem server_dispatch (knownKeys : Nat → CtxRomAuth.CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (choice : Choice n) (before : PublicState P × Bool) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch source view failure allocation erased helper sign writer n knownKeys control initial placeholder choice).run before =
      (fun result => (result.1, (result.2, before.2))) <$>
        (ordinaryServer source view failure allocation erased helper sign writer knownKeys control initial choice).run before.1 := by
  dsimp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch, StateT.run]
  rw [server_branch, map_apply, Functor.map_map]
  simp only [Prod.map_def, id_eq]

/-- Ordinary Server dispatch has no syntactic selected initial CTX seal/open query, including failure and refused installation paths. -/
theorem server_dispatch_zero (knownKeys : Nat → CtxRomAuth.CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (choice : Choice n) (before : PublicState P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch source view failure allocation erased helper sign writer n knownKeys control initial placeholder choice).run before).IsQueryBoundP StagePrivate 0 := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch, StateT.run, isQueryBoundP_map_iff] using
    server_private_zero source view failure allocation erased helper sign writer knownKeys control initial placeholder choice before.1

end Server

section Beacon
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
variable {source : RegistrationNativeMldsa.Source}

noncomputable def ordinaryBeacon (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (knownKeys : Nat → CtxRomAuth.CtxKey) (owner : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready) : Choice n →
    RegistrationNativePlatformBeaconMaterialFrontend.M source Auxiliary
      (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n)) (RustM (Option Pqxdh.Bytes))
  | .known output => RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.known crypto writer owner ready output
  | .hidden reference => RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.other crypto writer owner ready reference (knownKeys reference.slot.val)

/-- The ordinary sentinel also excludes selected initial opening in every actual Beacon material choice. -/
theorem beacon_branch (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (knownKeys : Nat → CtxRomAuth.CtxKey) (owner : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready) (choice : Choice n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch (Auxiliary := Auxiliary) crypto writer n knownKeys owner ready choice =
      ordinaryBeacon crypto writer knownKeys owner ready choice := by
  cases choice with
  | known output => rfl
  | hidden reference => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, ite_eq_right (reference_ne reference), ordinaryBeacon]

/-- Complete ordinary Beacon material handling has no syntactic selected initial CTX seal/open query, including every charge, abort and installer result. -/
theorem beacon_private_zero (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (choice : Choice n) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch crypto writer n knownKeys owner ready choice).run current).run env).IsQueryBoundP StagePrivate 0 := by
  cases choice with
  | known output => exact RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.chosen crypto writer owner current ready (.known output) env
  | hidden reference =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, ite_eq_right (reference_ne reference),
      RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.other]
    exact RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.chosen crypto writer owner current ready _ env

end Beacon


section Finish
open PqxdhServerAuthExperiment (Setup)
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds (FinishPrivate)
variable {I KemSK : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl

private theorem finish_environment (work : OracleComp (EnvEffects n) A) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (KemSK := KemSK)) work).IsQueryBoundP FinishPrivate 0 := by
  have embedding : RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (n := n) (KemSK := KemSK) =
      RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage ∘ₛ RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment := rfl
  rw [embedding, QueryImpl.simulateQ_compose]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds.stage _ 0
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.environment work)

private theorem finish_abort (owner current : SelectedOwner source) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformBeaconMaterialFrontend.abort
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment (n := n) (KemSK := KemSK)) owner).run current).run env).IsQueryBoundP FinishPrivate 0 := by
  simp only [RegistrationNativePlatformBeaconMaterialFrontend.abort, StateT.run, bind_apply, pure_apply, map_apply, lift_apply,
    Functor.map_map, bind_pure_comp, isQueryBoundP_map_iff]
  simpa only [simulateQ_spec_query] using finish_environment
    ((EnvEffects n).query (.inr (.advanceOwner owner.worldOwner .aborted)) : OracleComp (EnvEffects n) Bool)

/-- Ordinary completion retains its actual material request and all installer outcomes while making zero selected initial-key calls. -/
theorem finish_complete_zero (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete (n := n) (KemSK := KemSK) crypto writer
      n knownKeys owner ready).run current).run env).IsQueryBoundP FinishPrivate 0 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete, StateT.run, bind_apply,
    lift_apply, map_apply, Functor.map_map, bind_map_left, Prod.map,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.demand]
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨by simp only [FinishPrivate, not_false_eq_true, true_or], ?_⟩
  intro choice
  simp only [FinishPrivate, ite_false]
  cases choice with
  | none =>
    simpa only [seqRight_eq_bind, StateT.run, bind_apply, pure_apply, map_apply, bind_pure_comp,
      Functor.map_map, isQueryBoundP_map_iff, id_eq] using
      finish_abort (n := n) (KemSK := KemSK) owner current env
  | some choice =>
    exact RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds.stage _ 0 (beacon_private_zero crypto writer knownKeys owner current ready choice env)


private theorem finish_after (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (result : RustM (Option RegistrationBeaconReferenceRoot.Ready)) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after (n := n) (KemSK := KemSK) crypto writer
      n knownKeys owner result).run current).run env).IsQueryBoundP FinishPrivate 0 := by
  cases result with
  | fail error | div =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after,
      seqRight_eq_bind, StateT.run_map, StateT.run_bind, StateT.run_pure, bind_pure_comp, isQueryBoundP_map_iff] using
      finish_abort (n := n) (KemSK := KemSK) owner current env
  | ok result => cases result with
    | none =>
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after,
        seqRight_eq_bind, StateT.run_map, StateT.run_bind, StateT.run_pure, bind_pure_comp, isQueryBoundP_map_iff] using
        finish_abort (n := n) (KemSK := KemSK) owner current env
    | some ready => exact finish_complete_zero crypto writer knownKeys owner current ready env

/-- Complete ordinary corrected Finish has zero selected initial-key calls, including consumed owners, authentication failure and malformed or modified responses. -/
theorem finish_private_zero (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (knownKeys : Nat → CtxRomAuth.CtxKey) (packet : Option registration.ResponsePacket)
    (owner : SelectedOwner source) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish (n := n) setup wire n knownKeys source packet).run owner).run env).IsQueryBoundP FinishPrivate 0 := by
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
      apply (isQueryBoundP_bind (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds.prepared setup packet owner env) (m := 0) ?_).mono (by omega)
      rintro ⟨⟨result, current⟩, afterEnv⟩ _
      cases result with
      | fail error => exact finish_after setup.source wire.frameWrite knownKeys owner current (.fail error) afterEnv
      | div => exact finish_after setup.source wire.frameWrite knownKeys owner current .div afterEnv
      | ok outcome => cases outcome with
        | rejected => exact isQueryBoundP_pure _ _ _
        | finished ready => exact finish_after setup.source wire.frameWrite knownKeys owner current (.ok ready) afterEnv

end Finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.server_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.server_branch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.server_private_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.server_private_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.server_dispatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.server_dispatch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.server_dispatch_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.server_dispatch_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.beacon_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.beacon_branch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.beacon_private_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.beacon_private_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.finish_complete_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.finish_complete_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.finish_private_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds.finish_private_zero

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOrdinarySlotBounds
