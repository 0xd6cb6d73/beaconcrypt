-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord
/-! The receipt-aware selected Server path is compared directly with the original literal restricted hidden branch. No request-only replacement signer is introduced: the native signing receipt list, source platform state, restricted World and common cache remain. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Reference)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate evaluate_hom publication realRecord realFollowing realSelected)
variable {n : Nat} {W P E A Encoded : Type}

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem monad_lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (monadLift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

def effectLift : QueryImpl (EnvEffects n) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) :=
  fun query => (RegistrationNativePlatformEffectCompiler.Spec n).query (.inl query)

private theorem install_effects
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (control : pqxdh.ServerState) (slot : Slot n) (published : registration.PublishedServerResponse Encoded) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.realEffects world)
      (simulateQ effectLift (RegistrationHiddenInstall.install control slot published)) =
      simulateQ world (RegistrationHiddenInstall.install control slot published) := by
  cases prepared : peer.begin_peer_insert control published with
  | fail error | div => simp only [RegistrationHiddenInstall.install, prepared]; rfl
  | ok result => cases result with
    | Err previous => simp only [RegistrationHiddenInstall.install, prepared]; rfl
    | Ok pending =>
      rw [RegistrationHiddenInstall.install_native control slot published pending prepared]
      rfl

/-- Literal source insertion uses only the actual install capability, including every admission refusal and failed publication. -/
theorem after_effects
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (control : pqxdh.ServerState) (slot : Slot n)
    (published : RustM (RegistrationWorldServerPublication.Result Encoded)) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.realEffects world)
      (simulateQ effectLift (RegistrationHiddenInstall.after control slot published)) =
      simulateQ world (RegistrationHiddenInstall.after control slot published) := by
  cases published with
  | fail error | div => rfl
  | ok result => cases result with
    | Err previous => rfl
    | Ok published => exact install_effects world control slot published

private theorem effect_source
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (control : pqxdh.ServerState) (slot : Slot n)
    (published : RustM (RegistrationWorldServerPublication.Result Encoded)) :
    evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.realEffects world)
      (simulateQ RegistrationNativePlatformEffectCompiler.effect (RegistrationHiddenInstall.after control slot published)) =
      RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.runWorld (P := P) world
        (RegistrationHiddenInstall.after control slot published) := by
  have lifted : RegistrationNativePlatformEffectCompiler.effect (n := n) (Platform := PublicState P) =
      effectLift.liftTarget (StateT (PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n))) := rfl
  rw [lifted, simulateQ_liftTarget]
  funext before
  simp only [evaluate, monad_lift_apply, simulateQ_map, map_apply, Functor.map_map, Prod.map, id_eq,
    RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.runWorld, after_effects, StateT.run]

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

private theorem forward (initial : RegistrationBoundKeySchedule.PublicInitial) (output : PqxdhServerAuthKeySchedule.Output)
    (work : OracleComp (EnvEffects n) A) :
    simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer initial output)
      (simulateQ RegistrationNativePlatformPairedServerCompiler.forward work) =
      simulateQ RegistrationNativePlatformEffectCompiler.effect work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1

theorem branch_body (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : Reference n) (key : CtxKey) :
    RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer control initial
      (.hidden ⟨reference.slot, (key, reference.nonce)⟩) =
      (do let completed ← RegistrationNativePlatformBoundCompiler.liftPlatform
            (RegistrationNativePlatformRecordCompiler.record source view failure allocation erased helper initial
              (PqxdhDeploymentHiddenLayout.joinOutput (key, reference.nonce) RegistrationBoundPublication.fixedSeed))
          let published ← publication source sign writer completed
          simulateQ RegistrationNativePlatformEffectCompiler.effect (RegistrationHiddenInstall.after control reference.slot published)) := by
  simp only [RegistrationNativePlatformServerRestrictedService.branch, RegistrationNativePlatformPairedServerCompiler.hidden,
    simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPairedServerCompiler.target, forward]
  unfold RegistrationNativePlatformBoundCompiler.compile RegistrationNativePlatformBoundCompiler.program
  simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformBoundCompiler.target, bind_assoc]
  apply bind_congr
  intro completed
  cases completed with
  | fail error | div => simp only [RegistrationNativePlatformServerPublication.continueResult, publication]; rfl
  | ok result => cases result with
    | Err previous => simp only [RegistrationNativePlatformServerPublication.continueResult, publication]; rfl
    | Ok pending =>
      simp only [RegistrationNativePlatformServerPublication.continueResult, publication,
        simulateQ_spec_query, RegistrationNativePlatformBoundCompiler.target]
      rfl

/-- The original whole restricted hidden branch is exactly the literal source-local record followed by its original receipt-aware publication and installation. -/
theorem branch_source
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : Reference n) (key : CtxKey) :
    evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.realEffects world)
      (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer control initial
        (.hidden ⟨reference.slot, (key, reference.nonce)⟩)) =
      (do let completed ← realRecord source view failure allocation helper erased initial key reference.nonce
          realFollowing source world sign writer control reference.slot completed) := by
  rw [branch_body, (evaluate_hom _).map_bind]
  change (RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.closePublic world
    (RegistrationNativePlatformRecordCompiler.record source view failure allocation erased helper initial
      (PqxdhDeploymentHiddenLayout.joinOutput (key, reference.nonce) RegistrationBoundPublication.fixedSeed)) >>= _) = _
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.joined]
  apply bind_congr
  intro completed
  rw [(evaluate_hom _).map_bind]
  change (_ >>= _) = (_ >>= _)
  apply bind_congr
  intro published
  exact effect_source world control reference.slot published

/-- The actual selected stage and the original restricted hidden branch agree on every Rust outcome and the full receipt/platform/World/cache projection at an unused selected nonce. -/
theorem selected_source
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (decode : RawDecoder) (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : Reference n) (placeholder : ratchet.RatchetMaterial) (key : CtxKey)
    (before : PublicState P × (W × SourceState)) (fresh : reference.nonce ∉ before.2.2.selected.1.usedNonces) :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.project <$>
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.implementation world decode source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected source allocation helper sign writer
          control initial reference placeholder)).run before =
      (fun result => (some result.1, result.2)) <$>
        (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.realEffects world)
          (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer control initial
            (.hidden ⟨reference.slot, (key, reference.nonce)⟩))).run
              (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.project before) := by
  rw [branch_source]
  simpa only [realSelected, StateT.run_bind, StateT.run_map, map_bind] using
    RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.selected_source
      source view failure allocation helper world decode converted length erased sign writer control initial reference placeholder key before fresh

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource.after_effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource.after_effects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource.branch_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource.branch_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource.branch_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource.branch_body
