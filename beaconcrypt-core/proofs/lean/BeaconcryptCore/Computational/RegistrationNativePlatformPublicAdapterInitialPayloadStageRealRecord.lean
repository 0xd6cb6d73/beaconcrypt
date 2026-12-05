-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource
import BeaconcryptCore.Computational.RegistrationNativePlatformCtxStageMap
/-! The literal source-local seal, allocator and record writer in the receipt-aware selected comparison are the original restricted record compiler on the same platform and cache. This is a source execution identity, separate from the selected nonce stop and the effect-ledger bill. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord
open BeaconcryptCore.Refinement
open PqxdhRecordLiftInterface (EnvEffects)
open CtxRomAuth
open RegistrationNativePlatformBoundCompiler (PublicState)
variable {n : Nat} {W P E A B : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

noncomputable def externalCache (work : StateT P ProbComp A) : StateT (PublicState P × CtxRO.QueryCache) ProbComp A :=
  RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.platform
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external work)

noncomputable def keepWorld (work : StateT (PublicState P × CtxRO.QueryCache) ProbComp A) :
    StateT (PublicState P × (W × CtxRO.QueryCache)) ProbComp A := fun before =>
  (fun result => (result.1, (result.2.1, (before.2.1, result.2.2)))) <$> work.run (before.1, before.2.2)

noncomputable def closePublic
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (work : StateT P (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A) :
    StateT (PublicState P × (W × CtxRO.QueryCache)) ProbComp A :=
  RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.realEffects world)
    (RegistrationNativePlatformBoundCompiler.liftPlatform work)

private theorem externalCache_pure (value : A) : externalCache (pure value : StateT P ProbComp A) = pure value := by
  funext before
  simp only [externalCache, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.platform]
  rfl

private theorem externalCache_bind (work : StateT P ProbComp A) (next : A → StateT P ProbComp B) :
    externalCache (work >>= next) = (externalCache work >>= fun value => externalCache (next value)) := by
  funext before
  simp only [externalCache, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.platform,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external, StateT.run,
    StateT.monad_bind_def, StateT.bind, map_bind, bind_map_left, Functor.map_map]

private theorem externalCache_hom : Cslib.IsMonadHom (StateT P ProbComp)
    (StateT (PublicState P × CtxRO.QueryCache) ProbComp) externalCache :=
  .mk' externalCache_pure externalCache_bind

private theorem keepWorld_pure (value : A) :
    keepWorld (W := W) (pure value : StateT (PublicState P × CtxRO.QueryCache) ProbComp A) = pure value := by
  funext before
  simp only [keepWorld, StateT.run_pure, map_pure]
  rfl

private theorem keepWorld_bind (work : StateT (PublicState P × CtxRO.QueryCache) ProbComp A)
    (next : A → StateT (PublicState P × CtxRO.QueryCache) ProbComp B) :
    keepWorld (W := W) (work >>= next) = (keepWorld work >>= fun value => keepWorld (next value)) := by
  funext before
  simp only [keepWorld, StateT.run, StateT.monad_bind_def, StateT.bind, map_bind, bind_map_left]

private theorem keepWorld_hom : Cslib.IsMonadHom (StateT (PublicState P × CtxRO.QueryCache) ProbComp)
    (StateT (PublicState P × (W × CtxRO.QueryCache)) ProbComp) keepWorld :=
  .mk' keepWorld_pure keepWorld_bind

private theorem closePublic_pure
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp)) (value : A) :
    closePublic world (pure value : StateT P (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A) = pure value := by
  funext before
  simp only [closePublic, RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate]
  rfl

private theorem closePublic_bind
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (work : StateT P (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A)
    (next : A → StateT P (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) B) :
    closePublic world (work >>= next) = (closePublic world work >>= fun value => closePublic world (next value)) := by
  funext before
  simp only [closePublic, RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate,
    RegistrationNativePlatformBoundCompiler.liftPlatform, StateT.run, StateT.monad_bind_def, StateT.bind,
    map_bind, bind_map_left, simulateQ_map, simulateQ_bind, map_apply, Functor.map_map, Prod.map, id_eq]

private theorem closePublic_hom
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp)) :
    Cslib.IsMonadHom (StateT P (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)))
      (StateT (PublicState P × (W × CtxRO.QueryCache)) ProbComp) (closePublic world) :=
  .mk' (closePublic_pure world) (closePublic_bind world)

private theorem coins
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp)) (work : ProbComp A) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.realEffects world)
      (simulateQ RegistrationNativePlatformEffectCompiler.publicCoin work) =
      (StateT.lift work : StateT (W × CtxRO.QueryCache) ProbComp A) := by
  rw [← QueryImpl.simulateQ_compose]
  have leaves : RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.realEffects world ∘ₛ
      RegistrationNativePlatformEffectCompiler.publicCoin =
        (fun coin => StateT.lift (unifSpec.query coin : ProbComp _)) := by
    funext coin
    simp only [QueryImpl.apply_compose, RegistrationNativePlatformEffectCompiler.publicCoin,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.realEffects]
  rw [leaves]
  exact simulateQ_liftTarget (QueryImpl.ofLift unifSpec ProbComp) work |>.trans
    (congrArg (fun action => (StateT.lift action : StateT (W × CtxRO.QueryCache) ProbComp A))
      (simulateQ_ofLift_eq_self work))

/-- Every original external platform draw and stateful failure is retained by the original compiler beside the same receipt list, World and cache. -/
theorem public_source
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp)) (work : StateT P ProbComp A) :
    closePublic world (RegistrationNativePlatformEffectCompiler.compile work) = keepWorld (externalCache work) := by
  funext before
  simp only [closePublic, RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate,
    RegistrationNativePlatformBoundCompiler.liftPlatform, RegistrationNativePlatformEffectCompiler.compile,
    simulateQ_map, coins, map_apply, lift_apply, Functor.map_map, Prod.map, id_eq,
    keepWorld, externalCache, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.platform,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external, StateT.run]

section Seal
variable {left right : Type → Type} [Monad left] [LawfulMonad left] [Monad right] [LawfulMonad right]
variable {F : {X : Type} → left X → right X} (hom : Cslib.IsMonadHom left right F)
include hom
variable [primitive : AdapterSealPrimitive.Operations]

omit primitive in
private theorem simulate_hom {I X : Type} {spec : OracleSpec I}
    (handler : QueryImpl spec left) (work : OracleComp spec X) :
    F (simulateQ handler work) = simulateQ (fun query => F (handler query)) work := by
  induction work using OracleComp.inductionOn with
  | pure value => exact hom.map_pure _
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, hom.map_bind, ih]

/-- The literal source seal dispatcher commutes with retaining the source receipt, platform and cache coordinates through every allocator branch. -/
theorem seal_map (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E left) (request : record_effects.AeadSealRequest) :
    F (RegistrationNativePlatformSourceSealLower.sealing source view failure allocation request) =
      RegistrationNativePlatformSourceSealLower.sealing source view failure (fun bytes size => F (allocation bytes size)) request := by
  unfold RegistrationNativePlatformSourceSealLower.sealing
  rw [simulate_hom hom]
  apply congrArg (fun handler => simulateQ handler (AdapterSealNative.execute E request))
  funext query
  cases query with
  | reserve before capacity =>
    simp only [RegistrationNativePlatformSourceSealLower.handler, RegistrationNativePlatformSourceSeal.reserve, hom.map_map]
  | aead plaintext associated nonce key =>
    simp only [RegistrationNativePlatformSourceSealLower.handler, hom.map_pure]

end Seal
section Record
variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- The actual source-local seal in the restricted compiler retains every allocation and primitive branch under the same full state association. -/
theorem seal_source
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp)) (request : record_effects.AeadSealRequest) :
    closePublic world (RegistrationNativePlatformEffectCompiler.compile
      (RegistrationNativePlatformSourceSealLower.sealing source view failure allocation request)) =
      keepWorld (RegistrationNativePlatformSourceSealLower.sealing source view failure
        (fun bytes size => externalCache (allocation bytes size)) request) := by
  rw [public_source, seal_map externalCache_hom]

omit primitive in
private theorem hash_effect
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp)) (bytes : Pqxdh.Bytes) :
    closePublic world (RegistrationNativePlatformEffectCompiler.effect (Platform := P) (.inr (.hash bytes))) =
      keepWorld (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.hash (P := PublicState P) ((), bytes)) := by
  funext before
  simp only [closePublic, RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate,
    RegistrationNativePlatformBoundCompiler.liftPlatform, RegistrationNativePlatformEffectCompiler.effect,
    lift_apply, simulateQ_map, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.realEffects,
    map_apply, keepWorld, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.hash,
    StateT.run, Functor.map_map, Prod.map, id_eq]

omit primitive in
/-- The literal source mutable commitment hash has the same cache and erased transcript while retaining all native signing receipts and platform state. -/
theorem hash_source
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (erased transcript : commitment.CommitmentTranscript) :
    closePublic world (RegistrationNativePlatformSourceHashLower.hashing RegistrationNativePlatformEffectCompiler.effect erased transcript) =
      keepWorld (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback
        (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.hash (P := PublicState P)) erased transcript) := by
  unfold RegistrationNativePlatformSourceHashLower.hashing RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback
  rw [(closePublic_hom world).map_bind, keepWorld_hom.map_map]
  simp only [(closePublic_hom world).map_pure]
  rw [hash_effect, map_eq_bind_pure_comp]
  rfl

/-- The complete original restricted record compiler is the literal source record used by the selected publication comparison, with every original allocator and record-writer effect. -/
theorem record_source
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (erased : commitment.CommitmentTranscript) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (output : PqxdhServerAuthKeySchedule.Output) :
    closePublic world (RegistrationNativePlatformRecordCompiler.record source view failure allocation erased helper initial output) =
      keepWorld (RegistrationNativePlatformBoundPublication.record
        (RegistrationNativePlatformSourceSealLower.sealing source view failure
          (fun bytes size => externalCache (allocation bytes size)))
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback
          RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.hash erased)
        (fun request => externalCache (RegistrationNativePlatformSourceCompletion.writeWith helper request)) initial output) := by
  unfold RegistrationNativePlatformRecordCompiler.record
  rw [RegistrationNativePlatformCtxStageMap.record (closePublic_hom world),
    RegistrationNativePlatformCtxStageMap.record keepWorld_hom]
  congr 1
  · funext request
    exact seal_source source view failure allocation world request
  · funext transcript
    exact hash_source world erased transcript
  · funext request
    exact public_source world (RegistrationNativePlatformSourceCompletion.writeWith helper request)

/-- At actual selected material and fixed private seed, the restricted native record is exactly the complete source record in the receipt-aware Server comparison. -/
theorem joined
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (erased : commitment.CommitmentTranscript) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (key : CtxKey) (nonce : CtxRomAuth.CtxNonce) :
    closePublic world (RegistrationNativePlatformRecordCompiler.record source view failure allocation erased helper initial
      (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) RegistrationBoundPublication.fixedSeed)) =
      RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.realRecord source view failure allocation helper erased initial key nonce := by
  exact record_source source view failure allocation helper world erased initial
    (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) RegistrationBoundPublication.fixedSeed)

end Record
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.public_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.public_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.seal_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.seal_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.seal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.seal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.hash_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.joined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRealRecord.joined
