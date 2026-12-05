-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal
/-! Actual warm frontend Stage work is the charged unfiltered Stage source with the literal opaque backend retained. Only public-input instrumentation is normalized; operational nonce/seal histories, native World and shared cache remain. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (Source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}

def normalize (before : Source n KemSK ProviderState) : Source n KemSK ProviderState := (before.1, erase before.2)

noncomputable def lifted (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) (StateT (Source n KemSK ProviderState) ProbComp) :=
  fun query before => (fun result => (result.1, (before.1, erase result.2))) <$>
    (implementation decode crypto key query).run before.2

noncomputable def raw (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) (StateT (Source n KemSK ProviderState) ProbComp) :=
  fun query before => (fun result => (result.1, (before.1, result.2))) <$>
    (implementation decode crypto key query).run before.2

private theorem query_normalize (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain)
    (before : Source n KemSK ProviderState) :
    Prod.map id normalize <$> (raw decode crypto key query).run before =
      (lifted decode crypto key query).run (normalize before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.query_frame decode crypto key query before.2
  have mapped := congrArg (Functor.map (fun result => (result.1, (before.1, result.2)))) actual
  simpa only [raw, lifted, normalize, StateT.run, Functor.map_map, Prod.map, id_eq] using mapped

/-- The raw charged Stage interpreter and its actual public-input-normalized dictionary agree for arbitrary adaptive work while retaining the entire opaque backend and every operational history. -/
theorem raw_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (before : Source n KemSK ProviderState) :
    Prod.map id normalize <$> (simulateQ (raw decode crypto key) work).run before =
      (simulateQ (lifted decode crypto key) work).run (normalize before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ normalize (query_normalize decode crypto key) work before

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

/-- Raw Stage work leaves the entire opaque backend untouched and executes the literal charged source program on World and operational history. -/
theorem raw_program (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (before : Source n KemSK ProviderState) :
    (simulateQ (raw decode crypto key) work).run before =
      (fun result => (result.1, (before.1, result.2))) <$>
        (simulateQ (implementation decode crypto key) work).run before.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run, bind_apply,
      raw, map_bind, bind_map_left]
    apply bind_congr
    intro result
    exact ih result.1 (before.1, result.2)

variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)

/-- Every literal warm frontend Stage query is the exact charged source query, retaining the same complete opaque backend. -/
theorem query_source (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage query) =
      lifted (KemSK := KemSK) (ProviderState := ProviderState)
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key query := by
  cases query with
  | inl effect =>
    funext before
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world, PqxdhRecordLiftInterface.effectLift,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmWorldJournal.actual,
      CborRecordWorldSimulation.guarded, CborRecordWorldClient.refusal,
      PqxdhRecordLiftWorld.handler, lifted, implementation,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.worldLift,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world,
      StateT.run, Functor.map_map, erase,
      RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.project]
    rfl
  | inr request =>
    funext before
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.ctx, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual,
      lifted, implementation, StateT.run]
    rfl

/-- The literal warm embedding composes through arbitrary adaptive Stage work with no supplied source equality. -/
theorem program_source (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work) =
      simulateQ (lifted (KemSK := KemSK) (ProviderState := ProviderState)
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  exact query_source setup codec route wire sign seed scalar candidate provider key query


/-- The actual full warm frontend Stage program is the concrete charged source execution. No source equation, operational-history equality or nonce freshness is supplied by the caller. -/
theorem literal_source (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (before : Source n KemSK ProviderState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work)).run (normalize before) =
      Prod.map id normalize <$>
        (simulateQ (raw RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key) work).run before := by
  rw [program_source]
  exact (raw_source RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key work before).symm


/-- An arbitrary actual local Stage controller retains its complete local result/state and opaque backend while running the exact charged source World/history. -/
theorem state_source {Local : Type}
    (work : StateT Local (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n)) A)
    (localState : Local) (before : Source n KemSK ProviderState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage (work.run localState))).run (normalize before) =
      (fun result => (result.1, (before.1, erase result.2))) <$>
        (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
          (work.run localState)).run before.2 := by
  rw [literal_source, raw_program]
  simp only [Functor.map_map, Prod.map, id_eq, normalize]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.raw_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.raw_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.raw_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.raw_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.literal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.literal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.state_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.state_source
