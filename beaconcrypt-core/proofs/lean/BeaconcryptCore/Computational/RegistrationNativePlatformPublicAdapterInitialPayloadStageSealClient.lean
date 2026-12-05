-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger
/-! The actual selected initial seal and stateful source writer are compared before oracle interpretation. The single actual source commitment charge and every adaptive external writer coin remain in the same World/cache, including writer rejection and Rust failure. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State View project ctx realEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger (localSeal external publicProject external_source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate evaluate_hom)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post fromRecord)
variable {n : Nat} {P A : Type}

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

noncomputable def realClient
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput) :
    StateT P (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n))
      (Option (RustM RegistrationServerRecordExecutor.Result)) := do
  let reply ← StateT.lift (localSeal crypto key input)
  match reply with
  | none => pure none
  | some sealed => some <$> RegistrationNativePlatformEffectCompiler.compile (fromRecord writer (post.pending placeholder) sealed)

private theorem client_body
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput) :
    RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer post placeholder input =
      (do let reply ← StateT.lift (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall input)
          match reply with
          | none => pure none
          | some sealed => some <$> external (fromRecord writer (post.pending placeholder) sealed)) := by
  funext before
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client,
    StateT.run, StateT.monad_bind_def, StateT.bind, lift_apply, bind_map_left]
  apply bind_congr
  intro reply
  cases reply with
  | none => rfl
  | some sealed => simp only [external, map_apply, simulateQ_map]; rfl

/-- The actual selected leaf keeps the platform coordinate and agrees with the literal source-local AEAD/hash effect on the complete charged World/cache. -/
theorem seal_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (input : CtxSealInput) (before : P × State n) (fresh : input.nonce ∉ before.2.2.selected.1.usedNonces) :
    Prod.map id publicProject <$>
      (evaluate (ctx decode crypto key)
        (StateT.lift (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall input))).run before =
      (evaluate realEffects (StateT.lift (localSeal crypto key input))).run (publicProject before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.selected_seal decode crypto key input before.2 fresh
  have mapped := congrArg (Functor.map (fun result => (result.1, (before.1, result.2)))) actual
  simpa only [evaluate, lift_apply, simulateQ_map, map_apply, Functor.map_map, Prod.map, id_eq, publicProject, StateT.run] using mapped

/-- The entire actual selected seal/writer client preserves every source outcome, platform poststate, World effect charge and shared cache at a locally fresh nonce. -/
theorem client_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput)
    (before : P × State n) (fresh : input.nonce ∉ before.2.2.selected.1.usedNonces) :
    Prod.map id publicProject <$>
      (evaluate (ctx decode crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer post placeholder input)).run before =
      (evaluate realEffects (realClient crypto key writer post placeholder input)).run (publicProject before) := by
  rw [client_body, realClient, (evaluate_hom _).map_bind, (evaluate_hom _).map_bind]
  simp only [StateT.run_bind, map_bind]
  let rest : Option CtxRomRecord → P × View n → ProbComp (Option (RustM RegistrationServerRecordExecutor.Result) × P × View n) :=
    fun reply state => match reply with
    | none => pure (none, state)
    | some sealed => (fun result => (some result.1, result.2)) <$>
        (evaluate realEffects (RegistrationNativePlatformEffectCompiler.compile (fromRecord writer (post.pending placeholder) sealed))).run state
  trans ((evaluate (ctx decode crypto key)
    (StateT.lift (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall input))).run before >>= fun result =>
      rest result.1 (publicProject result.2))
  · apply bind_congr
    intro result
    cases result.1 with
    | none => simp only [(evaluate_hom _).map_pure, StateT.run_pure, map_pure, rest, Prod.map, id_eq]
    | some sealed =>
      have actual := external_source decode crypto key (fromRecord writer (post.pending placeholder) sealed) result.2
      have mapped := congrArg (Functor.map (fun value => (some value.1, value.2))) actual
      simpa only [(evaluate_hom _).map_map, map_apply, Functor.map_map, rest, Prod.map, id_eq, StateT.run] using mapped
  · have transported := congrArg (fun action => action >>= fun result => rest result.1 result.2)
      (seal_source decode crypto key input before fresh)
    simp only [bind_map_left, rest, Prod.map, id_eq] at transported
    convert transported using 1
    apply bind_congr
    intro result
    cases result.1 <;> simp only [(evaluate_hom _).map_pure, (evaluate_hom _).map_map,
      StateT.run_pure, StateT.run_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient.seal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient.seal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient.client_source
