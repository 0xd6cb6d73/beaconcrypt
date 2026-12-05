-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallKnownInstall
/-! Actual Server signing uses the original counted sampler and shared hash cache. Every signing attempt appends its chronological source receipt after sampling, retaining failed results and all reached World fields. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Sampling preserves its literal counted source coins and complete World under the enclosing native and Word lenses. -/
theorem sampled_word_source {Value : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (work : ProbComp Value) (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
      ((worldWorkH (sampledH work)).run before) =
      (byteWorldWork (PqxdhRecordLiftWorld.sampled work)).run (projW crypto root before) := by
  have compared := congrArg (fun work => (fun result => (result.1,
    ((({(projW crypto root before).1.1.1 with server := {(projW crypto root before).1.1.1.server with
      world := {(projW crypto root before).1.1.1.server.world with
        world := (result.2, (projW crypto root before).1.1.1.server.world.world.2)}}},
        (projW crypto root before).1.1.2), (projW crypto root before).1.2), (projW crypto root before).2))) <$> work)
    (sampled_render crypto root work before.1.1.server.world.world)
  simp only [worldWorkH, nativeWorkH, StateT.run, simulateQ_map, Functor.map_map,
    byteWorldWork, Prod.map_def, id_eq, projW, renderWord, native_world_render] at compared ⊢
  convert compared using 1; rfl

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  simpa only [StateT.run, Prod.map_def, id_eq] using StateT.run_map f work before
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl
private theorem modify_apply {S : Type} {m : Type → Type} [Monad m]
    (f : S → S) (before : S) : (modify f : StateT S m Unit) before = pure ((), f before) := rfl

private theorem receipt_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (receipt : RegistrationSigningShared.Receipt)
    (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
      ((nativeWorkH fun current => pure ((), {current with server := {current.server with world :=
        {current.server.world with signing := current.server.world.signing ++ [receipt]}}})).run before) =
      (byteLocalWork (modify fun current => {current with world :=
        (current.world.1, current.world.2 ++ [receipt])})).run (projW crypto root before) := by
  simp only [nativeWorkH, StateT.run, simulateQ_pure, map_pure,
    byteLocalWork, modify_apply, projW, renderWord]
  rfl

private theorem byte_signing_sign (credential : RegistrationNativeMldsa.Credential source)
    (request : registration.MldsaSigningRequest) (payload : MldsaTranscriptAuth.Payload)
    (digest : CtxRomAuth.CtxDigest) :
    (byteLocalWork (RegistrationNativePlatformServerCompletion.outgoing
      RegistrationNativePlatformMldsaProgram.coins (RegistrationNativeMldsa.owned source credential)
      (.sign request payload digest)) : StateT (StateB n source P KemSK) ProbComp _) = (do
      let reply ← byteWorldWork (PqxdhRecordLiftWorld.sampled (RegistrationNativeMldsa.owned source credential request))
      byteLocalWork (modify fun current => {current with world :=
        (current.world.1, current.world.2 ++ [⟨⟨request.public_key, payload,
          RegistrationSigningTrace.replyBytes reply⟩, digest⟩])})
      pure reply) := by
  rw [RegistrationNativePlatformServerCompletion.outgoing, byte_native_local]
  funext before
  simp only [byteEnvironmentWork, RegistrationNativePlatformServerCompletion.nativeOutgoing,
    RegistrationWorldSigning.outgoing, byteWorldWork, byteLocalWork, StateT.run,
    bind_apply, map_apply, pure_apply, modify_apply, map_pure, bind_pure_comp, Functor.map_map]
  rfl

/-- Both outgoing signing queries retain the original source reply, shared cache, counted sampler and every chronological attempt receipt. -/
theorem signing_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (credential : RegistrationNativeMldsa.Credential source)
    (query : RegistrationSigningShared.Spec.Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
      ((signingH credential query).run before) =
      (byteLocalWork (RegistrationNativePlatformServerCompletion.outgoing
        RegistrationNativePlatformMldsaProgram.coins (RegistrationNativeMldsa.owned source credential) query)).run
          (projW crypto root before) := by
  cases query with
  | hash request =>
      have same : (byteLocalWork (RegistrationNativePlatformServerCompletion.outgoing
          RegistrationNativePlatformMldsaProgram.coins (RegistrationNativeMldsa.owned source credential)
          (.hash request)) : StateT (StateB n source P KemSK) ProbComp _) =
            byteWorld (.inr (.hash (RegistrationInputs.hashBytes request))) := by
        rw [RegistrationNativePlatformServerCompletion.outgoing, byte_native_local]
        funext current
        simp only [byteEnvironmentWork, RegistrationNativePlatformServerCompletion.nativeOutgoing,
          RegistrationWorldSigning.outgoing, byteWorld, StateT.run, Functor.map_map]
        rfl
      rw [same]
      exact word_hash_render crypto root (RegistrationInputs.hashBytes request) before
  | sign request payload digest =>
      rw [byte_signing_sign]
      simp only [signingH, StateT.run_bind, StateT.run_pure,
        simulateQ_bind, simulateQ_pure, map_bind]
      rw [← sampled_word_source crypto root (RegistrationNativeMldsa.owned source credential request) before]
      simp only [bind_map_left]
      apply bind_congr
      intro actual
      have compared := congrArg (fun work => Prod.map (fun _ => actual.1) id <$> work)
        (receipt_source crypto root
          ⟨⟨request.public_key, payload, RegistrationSigningTrace.replyBytes actual.1⟩, digest⟩ actual.2)
      simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Prod.map_def, id_eq] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.sampled_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.sampled_word_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.signing_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.signing_source
