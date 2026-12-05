-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRoot

/-! Beacon agreement keeps its two detached local layers around the same observed Word computation. The intercepted root query retains its exact optional observation and pre-call receipt, while the ordinary request journal changes only the actual public request list. No native mask, new draw or source evaluator is added by these lenses. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

/-- Actual observed work is lifted once, preserving both detached local state layers around its complete reached result. -/
noncomputable def beaconBase
    (work : StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) A) :
    InitialOpening.BeaconM n source P KemSK A := fun owners environment before =>
  (fun result => (((result.1, owners), environment), result.2)) <$> work.run before

private theorem agreement_map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (post : A → B) (work : StateT S m A) (before : S) :
    (post <$> work) before = (fun result => (post result.1, result.2)) <$> work before := by
  change (post <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem native_base_run
    (work : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.OM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH)
    (before : List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconBaseH work).run owners).run environment).run before) =
      (fun result => (((result.1, owners), environment), result.2)) <$> work.run before := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconBaseH,
    StateT.run_lift, bind_pure_comp, StateT.run_map, Functor.map_map]

/-- Intercepted Beacon roots invoke the same original root program without a Server wrapper, mask or additional root draw. -/
noncomputable def beaconRoot (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain) :
    InitialOpening.BeaconM n source P KemSK Bool := beaconBase (rootProgram hmac index query)

/-- Actual intercepted root source restoration retains both local layers, complete native state and unchanged CTX without a caller invariant or frame. -/
theorem beacon_root_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((beaconRoot hmac index query).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconBaseH
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootProgramH hmac index query)).run owners).run
              (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  have law := Root.program_source decode ctxCrypto key crypto world stop direction ordinal hmac index query before ctx
  have mapped := congrArg (fun work => (fun result =>
    ((((result.1.1, owners), projectEnv key result.2.2.cache environment), result.1.2), result.2)) <$> work) law
  rw [native_base_run]
  simpa only [beaconRoot, beaconBase, StateT.run, agreement_map_apply, simulateQ_map, Functor.map_map] using mapped

/-- The same actual intercepted root result preserves every prefix field and the detached record-marker locality at its unchanged current ROM cut. -/
theorem beacon_root_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((Bool × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((beaconRoot hmac index query).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  simp only [beaconRoot, beaconBase, StateT.run, simulateQ_map, agreement_map_apply, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  have post := Root.program_prefix decode ctxCrypto key crypto world stop direction ordinal
    hmac index query before ctx held raw reached
  have frame := Root.program_frame decode ctxCrypto key crypto world stop direction ordinal
    hmac index query before ctx raw reached
  refine ⟨post, ?_⟩
  change Cache.SourceLocal key raw.1.2.2.1.1.server.world.world.primitive.2 environment.recordRequests
  rw [frame.2]
  exact localMarkers

/-- An ordinary Beacon agreement request appends its original public journal entry before the primitive callback, changing no lower state. -/
noncomputable def agreementJournal
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain) :
    InitialOpening.BeaconM n source P KemSK Unit :=
  StateT.lift (modify fun (environment : Env) =>
    {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1})

private noncomputable def nativeJournal
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.BM (n := n) (source := source) (P := P) (KemSK := KemSK) Unit :=
  StateT.lift (modify fun (environment : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH) =>
    {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1})

/-- The actual request journal restores the complete original local and lower states, together with the unchanged CTX, without a caller frame or source law. -/
theorem agreement_journal_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((agreementJournal query).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((nativeJournal query).run owners).run (projectEnv key ctx.2.cache environment)).run
            (before.1, projectState key ctx.2.cache before.2)) := by
  simp only [agreementJournal, nativeJournal, StateT.run_lift]
  rfl

/-- The actual public request-journal update preserves the incoming complete prefix and record-marker locality with no lower query or mask. -/
theorem agreement_journal_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((Unit × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((agreementJournal query).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  change result ∈ support (pure ((((((), owners),
    {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}), before), ctx))) at supported
  rw [support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact ⟨held, localMarkers⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconBase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_root_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_root_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_root_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_root_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreementJournal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreementJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement_journal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement_journal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement_journal_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement_journal_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconBase excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.finishNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconRoot includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconBase,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.rootProgram]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconRoot excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_root_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_root_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreementJournal includes [
  BeaconcryptCore.Computational.RegistrationWorldAgreement.recorded]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreementJournal excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectEnv]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.agreement_journal_prefix excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries]
