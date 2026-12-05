-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient
/-! The actual supplied initial record, shared commitment, response signing and response writer compile to the same ordinary CTX client. Actual admission/allocation/writer failures and final P/cache are retained. The local nonce-stop condition remains explicit until the actual source one-use/alias proof discharges it. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationSource
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource (platform hash)
variable {P E Encoded : Type}
variable [primitive : AdapterSealPrimitive.Operations]

private noncomputable def actualSeal (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E))) :
    record_effects.AeadSealRequest → StateT (P × CtxRO.QueryCache) ProbComp
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))) :=
  RegistrationNativePlatformSourceSealLower.sealing source view failure (fun bytes size => platform (allocation bytes size))

noncomputable def client
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (sign : registration.MldsaSigningRequest → StateT P ProbComp RegistrationSigningShared.SignReply)
    (encode : registration.SignedResponseView → StateT P ProbComp (RustM (core.option.Option Encoded)))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    StateT P (OracleComp Spec) (Option (RustM (RegistrationWorldServerPublication.Result Encoded))) := do
  let completed ← RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed
  match completed with
  | none => pure none
  | some result => some <$> (simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.compile sign encode)
      (RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.program result))

/-- The complete actual supplied record and response publication body is the key-free ordinary client on the same P/cache. -/
theorem joined (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (sign : registration.MldsaSigningRequest → StateT P ProbComp RegistrationSigningShared.SignReply)
    (encode : registration.SignedResponseView → StateT P ProbComp (RustM (core.option.Option Encoded)))
    (decode : RawDecoder) (erased : commitment.CommitmentTranscript)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (key : PqxdhSecretInputKdf.RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput)
    (seed : PqxdhRecordLiftSeed.Seed) (previous : P) (before : SourceState)
    (fresh : nonce ∉ before.selected.1.usedNonces) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode source.crypto key)
        ((client allocation writer sign encode initial placeholder nonce seed).run previous)).run before =
      (fun result => (some result.1, result.2)) <$>
        (RegistrationNativePlatformBoundPublication.program
          (actualSeal source view failure allocation)
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback hash erased)
          (fun request => platform (writer request))
          (fun query => RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.source sign encode (.inl query))
          (fun view => RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.source sign encode (.inr view))
          initial (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed)).run (previous, before.cache) := by
  let record := RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed
  let following : Option (RustM RegistrationServerRecordExecutor.Result) → P × CtxRO.QueryCache →
      ProbComp (Option (RustM (RegistrationWorldServerPublication.Result Encoded)) × P × CtxRO.QueryCache) :=
    fun result state =>
    match result with
    | none => pure (none, state)
    | some completed => (fun value => (some value.1, value.2)) <$>
        (RegistrationNativePlatformBoundPublication.after
          (fun query => RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.source sign encode (.inl query))
          (fun view => RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.source sign encode (.inr view)) completed).run state
  have step : ∀ (result : Option (RustM RegistrationServerRecordExecutor.Result)) (state : P) (component : SourceState),
      (fun output => (output.1.1, output.1.2, output.2.cache)) <$>
        (simulateQ (sourceImpl true decode source.crypto key)
          ((match result with
            | none => pure none
            | some completed => some <$> (simulateQ
                (RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.compile sign encode)
                (RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.program completed)) :
            StateT P (OracleComp Spec) _).run state)).run component = following result (state, component.cache) := by
    intro result state component
    cases result with
    | none => simp only [StateT.run_pure, simulateQ_pure, map_pure, following]
    | some completed =>
      have actual := RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.after_compiled source key decode sign encode completed (state, component)
      simpa only [StateT.run_map, simulateQ_map, StateT.run_map, Functor.map_map, following,
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.project] using
        congrArg (Functor.map (fun value => (some value.1, value.2))) actual
  change _ = _
  unfold client
  simp only [StateT.run_bind, simulateQ_bind, StateT.run_bind, map_bind]
  trans ((simulateQ (sourceImpl true decode source.crypto key) (record.run previous)).run before >>= fun value =>
    following value.1.1 (value.1.2, value.2.cache))
  · apply bind_congr
    intro value
    exact step value.1.1 value.1.2 value.2
  · rw [← bind_map_left (f := fun (value : (Option (RustM RegistrationServerRecordExecutor.Result) × P) × SourceState) =>
      (value.1.1, value.1.2, value.2.cache)) (g := fun value => following value.1 value.2)]
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadRecordSource.joined source view converted failure length allocation decode erased writer initial placeholder key nonce seed previous before fresh]
    simp only [bind_map_left, following, RegistrationNativePlatformBoundPublication.program,
      StateT.run_bind, map_bind]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationSource.joined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationSource.joined
