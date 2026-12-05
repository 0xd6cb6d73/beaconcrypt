-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal
/-! Full charged source stage journals inside the actual warm frontend/World/material-service closure. The actual eager opaque backend is retained unchanged by Stage work, beside all operational source history and original native state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmStageJournal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice Reference)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State Source embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate)
variable {n : Nat} {ι KemSK ProviderState Reader Response A S : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (materials : Slot n → PqxdhDeploymentHiddenLayout.Material) (key : CtxKey)

noncomputable def compiled (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (before : State n KemSK ProviderState) : ProbComp (A × State n KemSK ProviderState) :=
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider
        (fun slot => (materials slot).2))
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work)).run before.1)).run before.2

/-- Every adaptive literal Stage program uses the complete warm eager source carrier and the same operational journal; Stage code never modifies the opaque backend. -/
theorem program_source (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (before : State n KemSK ProviderState) :
    Prod.map id (embed materials) <$> compiled setup codec route wire sign seed scalar candidate provider materials key work before =
      (fun result => (result.1,
        (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials before.1.1, erase result.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation
          RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key) work).run (before.1.2, before.2) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.normalized_program setup codec route wire sign seed scalar candidate provider
    (fun slot => (materials slot).2) RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode key work before.1 before.2
  have mapped := congrArg (Functor.map (fun result =>
    (result.1, (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials result.2.1, result.2.2)))) actual
  simpa only [compiled, embed, StateT.run, Functor.map_map, Prod.map, id_eq, erase] using mapped

/-- Original native state carried by a Stage program is retained beside the actual warm source carrier and complete operational journal. -/
theorem stateful_source (work : StateT S (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n)) A)
    (native : S) (before : State n KemSK ProviderState) :
    Prod.map id (embed materials) <$> compiled setup codec route wire sign seed scalar candidate provider materials key (work.run native) before =
      (fun result => ((result.1, result.2.1),
        (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials before.1.1, erase result.2.2))) <$>
        (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation
          RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key) work).run (native, (before.1.2, before.2)) := by
  have actual := program_source setup codec route wire sign seed scalar candidate provider materials key (work.run native) before
  simpa only [evaluate, StateT.run, Functor.map_map] using actual


variable [primitive : AdapterSealPrimitive.Operations]
variable {P E : Type}

/-- The actual warm frontend closure executes every Server material branch with the full native receipt/platform state and operational source journal, on both nonce branches and every native result. -/
theorem server_source
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (choice : Choice n) (native : PublicState P) (before : State n KemSK ProviderState) :
    Prod.map id (embed materials) <$>
      compiled setup codec route wire sign seed scalar candidate provider materials key
        ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch setup.source view failure allocation erased helper sign writer
          selectedSlot knownKeys control initial placeholder choice).run native) before =
      (fun result => ((result.1, result.2.1),
        (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials before.1.1, result.2.2))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageServerJournal.branch setup.source view failure allocation erased helper sign writer
          selectedSlot knownKeys key control initial choice).run (native, (before.1.2, before.2)) := by
  have closed := stateful_source setup codec route wire sign seed scalar candidate provider materials key
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch setup.source view failure allocation erased helper sign writer
      selectedSlot knownKeys control initial placeholder choice) native before
  have leaf := RegistrationNativePlatformPublicAdapterInitialPayloadStageServerJournal.branch_source setup.source
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode view failure allocation erased helper sign writer selectedSlot knownKeys key
    control initial placeholder choice (native, (before.1.2, before.2))
  have mapped := congrArg (Functor.map (fun result => ((result.1, result.2.1),
    (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials before.1.1, result.2.2)))) leaf
  simp only [Functor.map_map, Prod.map, id_eq,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageServerJournal.normalize] at mapped
  exact closed.trans mapped

omit primitive in
/-- The actual warm frontend closure retains the complete native Beacon owner/environment, eager backend and operational journal through all current material Finish branches and installation/abort results. -/
theorem beacon_source {Auxiliary : Type} {mldsa : RegistrationNativeMldsa.Source}
    (writer : RawCtxMixedShared.Writer) (selectedSlot : Nat) (knownKeys : Nat → CtxKey)
    (owner current : RegistrationBeaconReferenceCompiler.SelectedOwner mldsa)
    (ready : RegistrationBeaconReferenceRoot.Ready) (choice : Choice n)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (before : State n KemSK ProviderState) :
    Prod.map id (embed materials) <$>
      compiled setup codec route wire sign seed scalar candidate provider materials key
        (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch setup.source writer selectedSlot knownKeys owner ready choice).run current).run env) before =
      (fun result => (result.1,
        (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials before.1.1, result.2))) <$>
        (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal.branch setup.source writer selectedSlot knownKeys key owner ready choice).run current).run env).run
          (before.1.2, before.2) := by
  have closed := program_source setup codec route wire sign seed scalar candidate provider materials key
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch setup.source writer selectedSlot knownKeys owner ready choice).run current).run env) before
  have leaf := RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconJournal.branch_source setup.source writer selectedSlot knownKeys key
    owner current ready choice env (before.1.2, before.2)
  have mapped := congrArg (Functor.map (fun result => (result.1,
    (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials before.1.1, result.2)))) leaf
  simp only [Functor.map_map, Prod.map, id_eq] at mapped
  exact closed.trans mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmStageJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmStageJournal.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmStageJournal.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmStageJournal.stateful_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmStageJournal.stateful_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmStageJournal.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmStageJournal.server_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmStageJournal.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmStageJournal.beacon_source
