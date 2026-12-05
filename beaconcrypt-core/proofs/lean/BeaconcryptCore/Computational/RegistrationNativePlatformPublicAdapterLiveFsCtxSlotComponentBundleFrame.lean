-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBundleProgram

/-! Actual Bundle owner-only execution rejoins over the same reached Word. Its exact World/writer scope internally supplies native detached-metadata frames, while all actual World, platform and CTX effects remain in the complete state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A E : Type} {base : OracleSpec I}

private theorem native_masked_run
    (work : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH work).run before =
      (fun result => (result.1,
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH result.2.1.1, result.2.1.2), result.2.2))) <$>
          work.run before := rfl

private theorem native_world_environment
    (lower : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (work : StateT (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n)
      (OracleComp (CellService.Spec + unifSpec)) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (result : A × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (supported : result ∈ support (simulateQ lower
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH work)).run before))) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPartH result.2.1.1.server.world =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPartH before.1.1.server.world := by
  rw [native_masked_run, source_world_work_run] at supported
  simp only [simulateQ_map, Functor.map_map] at supported
  obtain ⟨actual, _reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  rfl

private theorem native_platform_run (work : StateT P ProbComp A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH work).run before =
      (fun result => (result.1, (({before.1.1 with platform := result.2}, before.1.2), before.2))) <$>
        simulateQ RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins (work.run before.1.1.platform) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run, Functor.map_map]

private theorem native_platform_environment
    (lower : QueryImpl (CellService.Spec + unifSpec) ProbComp) (work : StateT P ProbComp A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (result : A × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (supported : result ∈ support (simulateQ lower
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH work).run before))) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPartH result.2.1.1.server.world =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPartH before.1.1.server.world := by
  rw [native_platform_run, simulateQ_map] at supported
  obtain ⟨actual, _reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  rfl

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

private theorem native_allowed_environment
    (lower : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed (E := E) (KemSK := KemSK) query)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (result : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (supported : result ∈ support (simulateQ lower
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleHandlerH setup checks representation created selected pairs
        publicKey challenge writer query).run before))) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPartH result.2.1.1.server.world =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPartH before.1.1.server.world := by
  rcases query with (query | query) | query
  · exact native_world_environment lower
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH query) before result supported
  · exact False.elim allowed
  · exact native_platform_environment lower (writer query) before result supported

private theorem native_restricted_environment
    (lower : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) A)
    (certificate : AllQueriesSatisfy work
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed (E := E) (KemSK := KemSK)))
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (result : A × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (supported : result ∈ support (simulateQ lower
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleHandlerH setup checks representation created
        selected pairs publicKey challenge writer) work).run before))) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPartH result.2.1.1.server.world =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.envPartH before.1.1.server.world := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      rfl
  | query_bind query continuation ih =>
      obtain ⟨allowed, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp certificate
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at supported
      obtain ⟨head, reached, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
      have frame := native_allowed_environment setup checks representation created selected pairs publicKey challenge writer
        lower query allowed before head reached
      exact (ih head.1 (tail head.1) head.2 result continued).trans frame

private def finishOwners (owners : RegistrationNativeBeaconFrontend.State source)
    (before : State n source P KemSK) : State n source P KemSK :=
  ((maskNative {maskNative before.1.1 with beacons := owners}, before.1.2), before.2)

private def nativeFinishOwners (owners : RegistrationNativeBeaconFrontend.State source)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH
    {RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1 with beacons := owners}, before.1.2), before.2)

private theorem finish_owners_source (key : CtxKey) (cache : CtxRO.QueryCache)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK) :
    projectState key cache (finishOwners owners before) = nativeFinishOwners owners (projectState key cache before) := by
  simp only [finishOwners, nativeFinishOwners, projectState, projectWord]
  rw [mask_native_source]
  rfl

private theorem finish_owners_prefix (key : CtxKey) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK)
    (held : PrefixInv key ctx before) : PrefixInv key ctx (finishOwners owners before) := by
  let current : State n source P KemSK := ((maskNative before.1.1, before.1.2), before.2)
  have currentHeld := BuildPreservation.mask_word_prefix key ctx before held
  let committed : State n source P KemSK := (({current.1.1 with beacons := owners}, current.1.2), current.2)
  have committedHeld : PrefixInv key ctx committed := currentHeld
  exact BuildPreservation.mask_word_prefix key ctx committed committedHeld

/-- Actual Bundle executes the exact owner-only original controller once and commits its returned owners over the same freshly reached Word, retaining every actual state field and original current masks. -/
noncomputable def bundle (index : Nat) : ServiceM n source P KemSK (RustM (Option (alloc.vec.Vec U8))) := do
  let before ← getNative
  let result ← simulateQ (handler setup checks representation created selected pairs publicKey challenge writer)
    ((program setup index).run before.beacons)
  let current ← getNative
  putNative {current with beacons := result.2}
  pure result.1

private theorem bundle_run (index : Nat) (before : State n source P KemSK) :
    (bundle setup checks representation created selected pairs publicKey challenge writer index).run before =
      (fun result => (result.1.1, finishOwners result.1.2 result.2)) <$>
        (simulateQ (handler setup checks representation created selected pairs publicKey challenge writer)
          ((program setup index).run (maskNative before.1.1).beacons)).run
            ((maskNative before.1.1, before.1.2), before.2) := by
  simp only [bundle, StateT.run_bind, StateT.run_map, get_native_run, put_native_run, pure_bind, map_pure, bind_pure_comp]
  rfl

attribute [local irreducible] handler program

private theorem native_bundle_owner_run
    (lower : QueryImpl (CellService.Spec + unifSpec) ProbComp) (index : Nat)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    simulateQ lower ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleH setup checks representation created
      selected pairs publicKey challenge writer index).run before) =
      (fun result => (result.1.1, nativeFinishOwners result.1.2 result.2)) <$>
        simulateQ lower ((simulateQ
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleHandlerH setup checks representation created
            selected pairs publicKey challenge writer)
          ((program setup index).run
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1).beacons)).run
              ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1, before.1.2), before.2)) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run, program_run]
  simp only [StateT.run_map, simulateQ_map, Functor.map_map]
  rw [← bind_pure_comp, ← bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro actual supported
  have frame := native_restricted_environment setup checks representation created selected pairs publicKey challenge writer
    lower ((program setup index).run (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1).beacons)
      (program_queries setup index (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1).beacons)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1, before.1.2), before.2) actual supported
  congr 1
  rw [← frame]
  rfl

/-- Complete actual Bundle derives its full reached combined Prefix from the same owner program and fresh commit, without a caller body, marker, source or poststate certificate. -/
theorem bundle_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (index : Nat)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((RustM (Option (alloc.vec.Vec U8)) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((bundle setup checks representation created selected pairs publicKey challenge writer index).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [bundle_run] at supported
  simp only [simulateQ_map, StateT.run_map] at supported
  obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  let started : State n source P KemSK := ((maskNative before.1.1, before.1.2), before.2)
  have startedHeld : PrefixInv key ctx started := BuildPreservation.mask_word_prefix key ctx before held
  have post := handler_program_prefix setup checks representation created selected pairs publicKey challenge writer
    decode ctxCrypto key crypto world stop direction ordinal ((program setup index).run started.1.1.beacons)
      started ctx startedHeld actual reached
  exact finish_owners_prefix key actual.2 actual.1.1.2 actual.1.2 post

/-- Complete actual Bundle restores the entire original native reply/Word marginal, retaining all writer failures and actual backend effects; original detached-metadata framing is supplied internally from the same supported native program. -/
theorem bundle_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (index : Nat)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((bundle setup checks representation created selected pairs publicKey challenge writer index).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleH setup checks representation created selected pairs
          publicKey challenge writer index).run (projectState key ctx.2.cache before)) := by
  let started : State n source P KemSK := ((maskNative before.1.1, before.1.2), before.2)
  have startedHeld : PrefixInv key ctx started := BuildPreservation.mask_word_prefix key ctx before held
  let merge : ((RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) →
      (RustM (Option (alloc.vec.Vec U8)) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :=
    fun actual => (actual.1.1, nativeFinishOwners actual.1.2 actual.2)
  have law := handler_program_source setup checks representation created selected pairs publicKey challenge writer
    decode ctxCrypto key crypto world stop direction ordinal ((program setup index).run started.1.1.beacons)
      started ctx startedHeld
  have transported := congrArg (fun work => merge <$> work) law
  rw [bundle_run, native_bundle_owner_run]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  simp_rw [finish_owners_source]
  have owners : (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH
      (projectNative key ctx.2.cache before.1.1)).beacons = (maskNative before.1.1).beacons := rfl
  simpa only [merge, started, Functor.map_map, projectState, projectWord, mask_native_source, owners] using transported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.getNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.putNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_program_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.program_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.bundle_source includes [
  OracleComp.bind_congr_of_forall_mem_support]
