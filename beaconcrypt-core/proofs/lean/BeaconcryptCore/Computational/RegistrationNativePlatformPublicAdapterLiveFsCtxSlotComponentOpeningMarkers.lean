-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconOpen

/-! Passive Beacon opening markers are restored from the exact answer retained by the already executed commitment query. This source-only metadata neither queries the oracle nor controls the runtime. It retains the original hash marker and adds the opening marker precisely for the same digest gate, including AEAD None and output-representation rejection. Its dependencies are local to the actual touched cache address; known aliases remain ordinary. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- The passive entered-call marker reads only the already retained digest at the actual public-metadata address. -/
noncomputable def payloadOpenMarker (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (context : record.OpenFrameContext) : SourceValue (List RegistrationWorldAgreement.RecordCall) :=
  fun key cache => match cache (payloadAddress material prepared context key) with
  | none => []
  | some digest => if digest.toList = absBytes context.commitment then [.openAead] else []

/-- The source-only local history retains the original hash-before-open chronology and all previous markers. -/
noncomputable def payloadMarkers (previous : SourceValue (List RegistrationWorldAgreement.RecordCall))
    (material : RawCtxSelectedMessageKey.Slot) (prepared : U64) (context : record.OpenFrameContext) :
    SourceValue (List RegistrationWorldAgreement.RecordCall) :=
  fun key cache => previous key cache ++ [.hash] ++ payloadOpenMarker material prepared context key cache

/-- At the already retained actual digest the passive marker is exactly the original commitment gate, regardless of the optional AEAD result. -/
theorem payload_open_marker_cached (key : CtxKey) (material : RawCtxSelectedMessageKey.Slot)
    (prepared : U64) (context : record.OpenFrameContext) (cache : CtxRO.QueryCache) (digest : CtxDigest)
    (cached : cache (payloadAddress material prepared context key) = some digest) :
    payloadOpenMarker material prepared context key cache =
      if digest.toList = absBytes context.commitment then [.openAead] else [] := by
  simp only [payloadOpenMarker, cached]

/-- The new passive call marker depends only on the address retained by the actual commitment query. -/
theorem payload_open_marker_local (key : CtxKey) (cut : Cache.Cut)
    (material : RawCtxSelectedMessageKey.Slot) (prepared : U64) (context : record.OpenFrameContext) :
    Cache.SourceLocal key (Cache.touch cut (payloadAddress material prepared context))
      (payloadOpenMarker material prepared context) := by
  have retained : Cache.touch cut (payloadAddress material prepared context) key
      (payloadAddress material prepared context key) = true := by
    simp only [Cache.touch, decide_true, Bool.true_or]
  intro cache
  simp only [payloadOpenMarker, Cache.restrict, QueryCache.ofFn, retained, ite_true]

/-- Existing local history and the new gate marker remain local at the actual grown current cache cut. -/
theorem payload_markers_local (key : CtxKey) (cut : Cache.Cut)
    (previous : SourceValue (List RegistrationWorldAgreement.RecordCall))
    (material : RawCtxSelectedMessageKey.Slot) (prepared : U64) (context : record.OpenFrameContext)
    (held : Cache.SourceLocal key cut previous) :
    Cache.SourceLocal key (Cache.touch cut (payloadAddress material prepared context))
      (payloadMarkers previous material prepared context) := by
  exact Cache.local_post key _ (fun key cache =>
      (previous key cache, payloadOpenMarker material prepared context key cache))
    (fun _ pair => pair.1 ++ [.hash] ++ pair.2)
    (Cache.local_pair key _ previous (payloadOpenMarker material prepared context)
      (Cache.local_mono key cut _ previous (Cache.below_touch key cut _) held)
      (payload_open_marker_local key cut material prepared context))

/-- Actual retained hash evidence restores the complete chronological source marker update. -/
theorem payload_markers_cached (key : CtxKey)
    (previous : SourceValue (List RegistrationWorldAgreement.RecordCall))
    (material : RawCtxSelectedMessageKey.Slot) (prepared : U64) (context : record.OpenFrameContext)
    (cache : CtxRO.QueryCache) (digest : CtxDigest)
    (cached : cache (payloadAddress material prepared context key) = some digest) :
    payloadMarkers previous material prepared context key cache =
      previous key cache ++ [.hash] ++
        if digest.toList = absBytes context.commitment then [.openAead] else [] := by
  unfold payloadMarkers
  rw [payload_open_marker_cached key material prepared context cache digest cached]

/-- The same actual payload support supplies both the passive marker gate and optional Slice reply, without inferring either branch from None. -/
theorem payload_abi_word_markers {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (payload : Slice U8) (ad : Array U8 151#usize) (sender : U64) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame payload ad sender = .ok (.Some context))
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (previous : SourceValue (List RegistrationWorldAgreement.RecordCall))
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (core.option.Option (Slice U8) × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((payloadAbiWord material prepared payload context).run before))).run (next, ctx))) :
    let native := RawCtxInterpretedArguments.toOpenInput
      (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key)
        (payloadInput material prepared payload context))
    ∃ digest, result.2.2.cache (payloadAddress material prepared context key) = some digest ∧
      ctx.cache ≤ result.2.2.cache ∧
      result.1.2.1.1.server.world.world.primitive.2 =
        Cache.touch before.1.1.server.world.world.primitive.2 (payloadAddress material prepared context) ∧
      payloadMarkers previous material prepared context key result.2.2.cache =
        previous key result.2.2.cache ++ [.hash] ++
          (if digest.toList = absBytes context.commitment then [.openAead] else []) ∧
      result.1.1 = RegistrationAuthenticationShared.openedBytes
        (if digest.toList = absBytes context.commitment then
          RawCtxSourceOpen.baseOpen crypto
            (RawCtxSourceOpen.baseInput native (RawCtxNativeFramePrelude.contextSlices context)) else none) := by
  dsimp only
  rw [payload_abi_word_run, payload_word_run,
    payload_world_run key material prepared payload ad sender context admitted crypto kdf world stop direction ordinal] at supported
  simp only [Functor.map_map, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  have cached := MldsaSharedAuthentication.query_cached
    (payloadAddress material prepared context key).2 ctx.cache raw reached
  refine ⟨raw.1, ?_, ?_, rfl, ?_, rfl⟩
  · cases material <;> exact cached.2
  · cases material <;> exact cached.1
  · apply payload_markers_cached
    cases material <;> exact cached.2

/-- The local metadata update retains every original field and represents only the original passive record history. -/
noncomputable def afterPayloadEnv (environment : Env) (material : RawCtxSelectedMessageKey.Slot)
    (prepared : U64) (context : record.OpenFrameContext) : Env :=
  { environment with recordRequests := payloadMarkers environment.recordRequests material prepared context }

/-- The actual grown current cut also contains every dependency of the complete updated local marker history. -/
theorem after_payload_env_local (key : CtxKey) (cut : Cache.Cut) (environment : Env)
    (material : RawCtxSelectedMessageKey.Slot) (prepared : U64) (context : record.OpenFrameContext)
    (held : Cache.SourceLocal key cut environment.recordRequests) :
    Cache.SourceLocal key (Cache.touch cut (payloadAddress material prepared context))
      (afterPayloadEnv environment material prepared context).recordRequests :=
  payload_markers_local key cut environment.recordRequests material prepared context held

/-- Same-answer growth and the actual retained digest restore all local metadata with the original conditional marker chronology. -/
theorem after_payload_env_source (key : CtxKey) (cut : Cache.Cut) (environment : Env)
    (material : RawCtxSelectedMessageKey.Slot) (prepared : U64) (context : record.OpenFrameContext)
    (before after : CtxRO.QueryCache) (digest : CtxDigest)
    (domain : Cache.Domain key cut before) (extension : before ≤ after)
    (held : Cache.SourceLocal key cut environment.recordRequests)
    (cached : after (payloadAddress material prepared context key) = some digest) :
    projectEnv key after (afterPayloadEnv environment material prepared context) =
      { projectEnv key before environment with recordRequests :=
        (projectEnv key before environment).recordRequests ++ [.hash] ++
          (if digest.toList = absBytes context.commitment then [.openAead] else []) } := by
  have old := Cache.local_extension key cut environment.recordRequests before after domain extension held
  have markers := payload_markers_cached key environment.recordRequests material prepared context after digest cached
  simp only [afterPayloadEnv, projectEnv, markers, old]

/-- Actual completed payload support derives the complete local metadata restoration and its new-cut locality from incoming local prefix fields. -/
theorem after_payload_env_on_support {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (material : RawCtxSelectedMessageKey.Slot) (prepared : U64)
    (payload : Slice U8) (ad : Array U8 151#usize) (sender : U64) (context : record.OpenFrameContext)
    (admitted : record.OpenFrameContext.from_frame payload ad sender = .ok (.Some context))
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (environment : Env) (before : State n source P KemSK) (next : Nat)
    (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.1.1.server.world.world.primitive.2 ctx.cache)
    (held : Cache.SourceLocal key before.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (core.option.Option (Slice U8) × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((payloadAbiWord material prepared payload context).run before))).run (next, ctx))) :
    ∃ digest, result.2.2.cache (payloadAddress material prepared context key) = some digest ∧
      projectEnv key result.2.2.cache (afterPayloadEnv environment material prepared context) =
        { projectEnv key ctx.cache environment with recordRequests :=
          (projectEnv key ctx.cache environment).recordRequests ++ [.hash] ++
            (if digest.toList = absBytes context.commitment then [.openAead] else []) } ∧
      Cache.SourceLocal key result.1.2.1.1.server.world.world.primitive.2
        (afterPayloadEnv environment material prepared context).recordRequests := by
  obtain ⟨digest, cached, extension, cut, _markers, _reply⟩ :=
    payload_abi_word_markers key material prepared payload ad sender context admitted crypto kdf world stop direction ordinal
      environment.recordRequests before next ctx result supported
  refine ⟨digest, cached, ?_, ?_⟩
  · exact after_payload_env_source key before.1.1.server.world.world.primitive.2 environment material prepared context
      ctx.cache result.2.2.cache digest domain extension held cached
  · rw [cut]
    exact after_payload_env_local key before.1.1.server.world.world.primitive.2 environment material prepared context held

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadOpenMarker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadOpenMarker
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadMarkers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadMarkers
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_open_marker_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_open_marker_cached
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_open_marker_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_open_marker_local
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_markers_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_markers_local
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_markers_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_markers_cached
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_markers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_markers
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.afterPayloadEnv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.afterPayloadEnv
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_env_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_env_local
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_env_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_env_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_env_on_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_env_on_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadOpenMarker includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadAddress]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadMarkers includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadOpenMarker]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_markers_local includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_mono,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_open_marker_local]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_markers includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_world_run,
  BeaconcryptCore.Computational.MldsaSharedAuthentication.query_cached]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.afterPayloadEnv includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadMarkers]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_env_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_extension,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_markers_cached]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_env_on_support includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_abi_word_markers,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_env_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_payload_env_local]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payloadOpenMarker excludes [
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle,
  BeaconcryptCore.Computational.RawCtxSourceOpen.baseOpen,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
