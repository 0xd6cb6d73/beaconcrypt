-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemandSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource
/-! The literal eager selective backend retains the complete operational initial-key journal beside its actual provider, opaque KEM pool, signing receipts, World and common cache. Public-input instrumentation is the only selected history quotient. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution (restore)
variable {n : Nat} {ι KemSK ProviderState Reader Response : Type} {base : OracleSpec ι}

abbrev State (n : Nat) (KemSK ProviderState : Type) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × SourceState
abbrev Source (n : Nat) (KemSK ProviderState : Type) :=
  RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState ×
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n × SourceState)

def embed (materials : Slot n → PqxdhDeploymentHiddenLayout.Material) (before : State n KemSK ProviderState) : Source n KemSK ProviderState :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials before.1.1,
    (before.1.2, RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before.2))

private theorem frame_restore (before after : SourceState)
    (keeps : RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.Keeps before after) :
    RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase after =
      { RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before with cache := after.cache } := by
  change SourceState.mk _ _ _ = SourceState.mk _ _ _
  exact congrArg₂ (fun selected others => SourceState.mk selected others after.cache) keeps.1 keeps.2

variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (materials : Slot n → PqxdhDeploymentHiddenLayout.Material) (key : CtxKey)

noncomputable def compiled : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK)
    (StateT (State n KemSK ProviderState) ProbComp) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend setup codec route wire sign seed scalar candidate provider
        (fun slot => (materials slot).2) query).run before.1)).run before.2

noncomputable def actual : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK)
    (StateT (Source n KemSK ProviderState) ProbComp) := fun query before =>
  (fun result => (result.1.1, (result.1.2,
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase result.2,
      { RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before.2.2 with cache := result.2.primitive.2 })))) <$>
    (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.actual setup wire sign seed scalar candidate provider query).run before.1)).run
        (restore before.2.1 before.2.2.cache)

/-- Every literal eager backend callback retains its complete actual source state and complete operational journal; its public-only frame and source marginal are discharged internally. -/
theorem query_source (query : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK).Domain)
    (before : State n KemSK ProviderState) :
    Prod.map id (embed materials) <$> (compiled setup codec route wire sign seed scalar candidate provider materials key query).run before =
      (actual setup codec route wire sign seed scalar candidate provider query).run (embed materials before) := by
  have marginal := RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend_source setup codec route wire sign seed scalar candidate provider
    materials query before.1.1 (restore before.1.2 before.2.cache) before.2 key
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.erase_restore] at marginal
  let rebuild := fun result : ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK).Range query ×
      (RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState ×
        (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n × CtxRO.QueryCache))) =>
    (result.1, (result.2.1, (result.2.2.1,
      { RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before.2 with cache := result.2.2.2 })))
  have mapped := congrArg (Functor.map rebuild) marginal
  simp only [Functor.map_map, rebuild, StateT.run, restore] at mapped
  unfold compiled actual
  simp only [StateT.run, Functor.map_map, Prod.map, id_eq, embed]
  trans (fun result => (result.1.1,
    (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials result.1.2.1,
      (result.1.2.2, { RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase before.2 with cache := result.2.cache })))) <$>
      (simulateQ (sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend setup codec route wire sign seed scalar candidate provider
          (fun slot => (materials slot).2) query).run before.1)).run before.2
  · simp only [map_eq_bind_pure_comp]
    apply bind_congr_of_forall_mem_support
    intro result supported
    have keeps := RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.backend_frame setup codec route wire sign seed scalar candidate provider
      (fun slot => (materials slot).2) true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key query before.1 before.2 result supported
    dsimp only [Function.comp_apply]
    rw [frame_restore before.2 result.2 keeps]
  · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase,
      AdaptiveCtxSharedModes.replaceEntryPublic, restore, StateT.run, Prod.mk.eta] using mapped


/-- The actual eager material/KEM/publication backend comparison composes through arbitrary adaptive calls while retaining every operational journal coordinate beside the embedded source state. -/
theorem program_source {A : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK) A)
    (before : State n KemSK ProviderState) :
    Prod.map id (embed materials) <$>
      (simulateQ (compiled setup codec route wire sign seed scalar candidate provider materials key) work).run before =
      (simulateQ (actual setup codec route wire sign seed scalar candidate provider) work).run (embed materials before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ (embed materials)
    (query_source setup codec route wire sign seed scalar candidate provider materials key) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.program_source
