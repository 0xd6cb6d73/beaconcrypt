-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentCreateFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesBeaconRun

/-! Actual creation keeps passive marker functions while its underlying World and provider effects evolve normally. The exact syntax certificate is supplied internally by the original owner program, allowing fresh frontend commits to obtain marker locality from the same reached Word. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

private theorem masked_work_run (work : ServiceM n source P KemSK A) (before : State n source P KemSK) :
    (finishNative work).run before =
      (fun result => (result.1, ((maskNative result.2.1.1, result.2.1.2), result.2.2))) <$> work.run before := rfl

private theorem world_markers
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT (RecordState n) (OracleComp ServiceSpec) A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((finishNative (worldWork work)).run before))).run ctx)) :
    result.1.2.1.1.server.world.recordRequests = before.1.1.server.world.recordRequests := by
  rw [masked_work_run, world_work_run] at supported
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, _reached, matching⟩ := supported
  rw [← matching]
  rfl

private theorem provider_markers
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((provider work).run before))).run ctx)) :
    result.1.2.1.1.server.world.recordRequests = before.1.1.server.world.recordRequests := by
  rw [provider_run, support_map] at supported
  obtain ⟨actual, _reached, matching⟩ := supported
  rw [← matching]

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

private theorem allowed_markers
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (edPin : Array U8 32#usize) (keyId : U64)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (allowed : QueryAllowed (n := n) (KemSK := KemSK) edPin keyId query)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : ((RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((trusted setup checks representation created selected pairs publicKey challenge query).run before))).run ctx)) :
    result.1.2.1.1.server.world.recordRequests = before.1.1.server.world.recordRequests := by
  rcases allowed with ⟨coin, rfl⟩ | (rfl | rfl)
  · exact world_markers decode ctxCrypto key crypto world stop direction ordinal (effects (.inl coin)) before ctx result supported
  · exact provider_markers decode ctxCrypto key crypto world stop direction ordinal
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr (.inl .create))) before ctx result supported
  · exact world_markers decode ctxCrypto key crypto world stop direction ordinal
      (effects (.inr (.appendOwner keyId edPin .fresh))) before ctx result supported

private theorem markers_bind_run {B : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ServiceM n source P KemSK A) (next : A → ServiceM n source P KemSK B)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((work >>= next).run before))).run ctx =
      (do let result ← (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal) (work.run before))).run ctx
          (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              ((next result.1.1).run result.1.2))).run result.2) := by
  simp only [simulateQ_bind, StateT.run_bind]

private theorem restricted_markers
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (edPin : Array U8 32#usize) (keyId : U64)
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A)
    (certificate : AllQueriesSatisfy work (QueryAllowed (n := n) (KemSK := KemSK) edPin keyId))
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ (trusted setup checks representation created selected pairs publicKey challenge) work).run before))).run ctx)) :
    result.1.2.1.1.server.world.recordRequests = before.1.1.server.world.recordRequests := by
  induction work using OracleComp.inductionOn generalizing before ctx result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run] at supported
      subst result
      rfl
  | query_bind query continuation ih =>
      obtain ⟨allowed, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp certificate
      simp only [simulateQ_bind, simulateQ_spec_query] at supported
      rw [markers_bind_run] at supported
      obtain ⟨head, reached, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
      have headFrame := allowed_markers setup checks representation created selected pairs publicKey challenge
        decode ctxCrypto key crypto world stop direction ordinal edPin keyId query allowed before ctx head reached
      exact (ih head.1.1 (tail head.1.1) head.1.2 head.2 result continued).trans headFrame

/-- The actual complete owner-creation program retains the same passive marker function through all changing backend/provider effects, deriving its precise query scope internally. -/
theorem program_markers
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (((RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ (trusted setup checks representation created selected pairs publicKey challenge)
          (program setup edPin mlPin keyId owners)).run before))).run ctx)) :
    result.1.2.1.1.server.world.recordRequests = before.1.1.server.world.recordRequests :=
  restricted_markers setup checks representation created selected pairs publicKey challenge
    decode ctxCrypto key crypto world stop direction ordinal edPin keyId (program setup edPin mlPin keyId owners)
      (program_queries setup edPin mlPin keyId owners) before ctx result supported

/-- Captured actual initial markers are local to the reached World cut, with locality and full Prefix supplied internally from the same supported creation result. -/
theorem program_marker_local
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ (trusted setup checks representation created selected pairs publicKey challenge)
          (program setup edPin mlPin keyId owners)).run before))).run ctx)) :
    Cache.SourceLocal key result.1.2.1.1.server.world.world.primitive.2 before.1.1.server.world.recordRequests := by
  have post := program_prefix setup checks representation created selected pairs publicKey challenge
    decode ctxCrypto key crypto world stop direction ordinal edPin mlPin keyId owners before ctx held result supported
  have markers := program_markers setup checks representation created selected pairs publicKey challenge
    decode ctxCrypto key crypto world stop direction ordinal edPin mlPin keyId owners before ctx result supported
  rw [← markers]
  exact post.2.2.1.2

private noncomputable def createBody (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) :
    StateT (RegistrationNativeBeaconFrontend.State source) (StateT Env (ServiceM n source P KemSK)) (RustM (Option Nat)) :=
  fun owners environment => (fun actual => (actual, environment)) <$>
    simulateQ (trusted setup checks representation created selected pairs publicKey challenge)
      (program setup edPin mlPin keyId owners)

private theorem create_body_run (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env) :
    ((createBody (n := n) (P := P) setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run owners).run environment =
      (fun actual => (actual, environment)) <$>
        simulateQ (trusted setup checks representation created selected pairs publicKey challenge)
          (program setup edPin mlPin keyId owners) := rfl

/-- Actual Create runs the original owner program once and commits its returned owners and unchanged local metadata over the freshly reached Word, retaining original current-only masks and all backend effects. -/
noncomputable def create (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) :
    ServiceM n source P KemSK (RustM (Option Nat)) :=
  beaconWork (createBody setup checks representation created selected pairs publicKey challenge edPin mlPin keyId)

attribute [local irreducible] trusted program

private theorem create_run (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : State n source P KemSK) :
    (create setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run before =
      let started := maskNative before.1.1
      let environment := envPart started.server.world
      (fun result => (result.1.1, BeaconFinish.rejoin result.1.2 environment result.2)) <$>
        (simulateQ (trusted setup checks representation created selected pairs publicKey challenge)
          (program setup edPin mlPin keyId started.beacons)).run ((started, before.1.2), before.2) := by
  rw [create, beacon_work_run]
  dsimp only
  rw [create_body_run]
  simp only [StateT.run_map, bind_pure_comp, Functor.map_map]
  rfl

private theorem native_create_run (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.createH setup checks representation created selected pairs
      publicKey challenge edPin mlPin keyId).run before =
      let started := RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1
      let environment := RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPartH started.server.world
      (fun result => (result.1.1, RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
        result.1.2 environment result.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH setup checks representation created
          selected pairs publicKey challenge) (program setup edPin mlPin keyId started.beacons)).run
            ((started, before.1.2), before.2) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.createH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run, program_run]
  simp only [StateT.run_map, Functor.map_map]

/-- Every actual Create result preserves the complete combined prefix, deriving detached-marker locality internally from the same reached owner-program result before the original fresh merge. -/
theorem create_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((RustM (Option Nat) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((create setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [create_run] at supported
  simp only [simulateQ_map, StateT.run_map] at supported
  obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  let started : State n source P KemSK := ((maskNative before.1.1, before.1.2), before.2)
  have startedHeld : PrefixInv key ctx started := BuildPreservation.mask_word_prefix key ctx before held
  have post := program_prefix setup checks representation created selected pairs publicKey challenge
    decode ctxCrypto key crypto world stop direction ordinal edPin mlPin keyId started.1.1.beacons
      started ctx startedHeld actual reached
  have localMarkers := program_marker_local setup checks representation created selected pairs publicKey challenge
    decode ctxCrypto key crypto world stop direction ordinal edPin mlPin keyId started.1.1.beacons
      started ctx startedHeld actual reached
  exact BeaconFinish.rejoin_prefix key actual.2 actual.1.1.2 (envPart started.1.1.server.world)
    actual.1.2 post localMarkers

private theorem initial_env_source (key : CtxKey) (cache : CtxRO.QueryCache)
    (before : Native n source P)
    (localMarkers : Cache.SourceLocal key before.server.world.world.primitive.2 before.server.world.recordRequests) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPartH
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH (projectNative key cache before)).server.world =
      projectEnv key cache (envPart (maskNative before).server.world) := by
  exact congrArg (fun markers => (⟨before.server.world.auxiliary, before.server.world.requests,
    markers, before.server.world.signing⟩ : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH))
      (localMarkers cache).symm

/-- Complete actual Create restores its original reply and entire native Word jointly with unchanged complete CTX; all captured-marker and reached-prefix facts are derived internally from the same execution. -/
theorem create_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((create setup checks representation created selected pairs publicKey challenge edPin mlPin keyId).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.createH setup checks representation created selected pairs
            publicKey challenge edPin mlPin keyId).run (projectState key ctx.2.cache before)) := by
  let started : State n source P KemSK := ((maskNative before.1.1, before.1.2), before.2)
  have startedHeld : PrefixInv key ctx started := BuildPreservation.mask_word_prefix key ctx before held
  let environment := envPart started.1.1.server.world
  let owners := started.1.1.beacons
  let raw := (simulateQ (Component.source decode ctxCrypto key)
    (simulateQ (evaluateCells crypto world stop direction ordinal)
      ((simulateQ (trusted setup checks representation created selected pairs publicKey challenge)
        (program setup edPin mlPin keyId owners)).run started))).run ctx
  let merge : (((RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) →
      ((RustM (Option Nat) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
        (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) := fun actual =>
    ((actual.1.1.1, RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
      actual.1.1.2 (projectEnv key actual.2.2.cache environment) actual.1.2), actual.2)
  have law := program_joint_source setup checks representation created selected pairs publicKey challenge
    decode ctxCrypto key crypto world stop direction ordinal edPin mlPin keyId owners started ctx startedHeld
  have transported := congrArg (fun actual => merge <$> actual) law
  rw [create_run]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  calc
    _ = merge <$> ((fun actual => ((actual.1.1, projectState key actual.2.2.cache actual.1.2), actual.2)) <$> raw) := by
      rw [Functor.map_map]
      rw [← bind_pure_comp, ← bind_pure_comp]
      apply bind_congr_of_forall_mem_support
      intro actual supported
      have localMarkers := program_marker_local setup checks representation created selected pairs publicKey challenge
        decode ctxCrypto key crypto world stop direction ordinal edPin mlPin keyId owners started ctx startedHeld actual supported
      congr 1
      change ((actual.1.1.1, projectState key actual.2.2.cache
        (BeaconFinish.rejoin actual.1.1.2 environment actual.1.2)), actual.2) = _
      rw [BeaconFinish.rejoin_source key actual.2.2.cache actual.1.1.2 environment actual.1.2 localMarkers]
      rfl
    _ = merge <$> ((fun actual => (actual, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.trustedCreateH setup checks representation created
            selected pairs publicKey challenge) (program setup edPin mlPin keyId owners)).run
              (projectState key ctx.2.cache started))) := transported
    _ = _ := by
      rw [native_create_run, simulateQ_map, Functor.map_map]
      dsimp only [merge, owners, environment, started]
      simp only [projectState, projectWord, mask_native_source]
      rw [initial_env_source key ctx.2.cache before.1.1 held.2.2.1.2, Functor.map_map]
      rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_markers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_markers

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_marker_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_marker_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_markers includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_markers excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.PrefixInv]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_marker_local includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_markers,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.beaconWork,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.createH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_marker_local,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_joint_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejoin_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.create_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.createH]
