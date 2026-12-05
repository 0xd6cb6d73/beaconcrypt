-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmWorldJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmClosureJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter
/-! The full actual saved frontend closure has a concrete warm source dictionary. Actual eager KEM/material/publication callbacks, canonical World and charged selected operations retain all opaque/native state and operational history. Only publicInputs is normalized. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State Source embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource (component)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (materials : Slot n → PqxdhDeploymentHiddenLayout.Material) (key : CtxKey)

noncomputable def compiled : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)
    (StateT (State n KemSK ProviderState) ProbComp) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (component RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider
        (fun slot => (materials slot).2) query).run before.1)).run before.2

noncomputable def actual : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)
    (StateT (Source n KemSK ProviderState) ProbComp)
  | .inl query => RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual setup codec route wire sign seed scalar candidate provider query
  | .inr (.inl query) => fun before => (fun result => (result.1, (before.1, result.2))) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmWorldJournal.actual setup codec route query).run before.2
  | .inr (.inr query) => fun before => (fun result => (result.1, (before.1, erase result.2))) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.ctx
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key query).run before.2

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- Every literal saved frontend closure leaf has the concrete warm source execution, preserving the complete material/KEM/provider/receipt state and operational journal without a caller source relation. -/
theorem query_source (query : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain)
    (before : State n KemSK ProviderState) :
    Prod.map id (embed materials) <$> (compiled setup codec route wire sign seed scalar candidate provider materials key query).run before =
      (actual setup codec route wire sign seed scalar candidate provider key query).run (embed materials before) := by
  rcases query with backend | world | request
  · have same := RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.shared_source
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend setup codec route wire sign seed scalar candidate provider
        (fun slot => (materials slot).2) backend).run before.1)
      (RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.backend_bound setup codec route wire sign seed scalar candidate provider
        (fun slot => (materials slot).2) backend before.1)
    have sameRun := congrArg (fun operation => operation.run before.2) same
    dsimp only [StateT.run] at sameRun
    have old := RegistrationNativePlatformPublicAdapterInitialPayloadWarmClosureJournal.query_source setup codec route wire sign seed scalar candidate provider
      materials key (.inl backend) before
    simpa only [compiled, actual, RegistrationNativePlatformPublicAdapterInitialPayloadWarmClosureJournal.compiled,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmClosureJournal.actual,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler, StateT.run, sameRun] using old
  · have same := RegistrationNativePlatformPublicAdapterInitialPayloadNonceSourceFrame.shared_source
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.world setup codec route world).run before.1)
      (RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.world_bound setup codec route world before.1)
    have sameRun := congrArg (fun operation => operation.run before.2) same
    dsimp only [StateT.run] at sameRun
    have old := RegistrationNativePlatformPublicAdapterInitialPayloadWarmClosureJournal.query_source setup codec route wire sign seed scalar candidate provider
      materials key (.inr (.inl world)) before
    simpa only [compiled, actual, RegistrationNativePlatformPublicAdapterInitialPayloadWarmClosureJournal.compiled,
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmClosureJournal.actual,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler, StateT.run, sameRun] using old
  · have native := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.query_frame
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key (.inr request) (before.1.2, before.2)
    have mapped := congrArg (Functor.map (fun result => (result.1,
      (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials before.1.1, result.2)))) native
    simpa only [compiled, actual, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.ctx,
      RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.implementation,
      RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.ctx,
      StateT.run, bind_pure_comp, simulateQ_map, simulateQ_spec_query, map_apply,
      Functor.map_map, Prod.map, id_eq, embed, erase] using mapped

/-- The concrete warm source dictionary composes through every adaptive frontend program and retains all native/frontend/monitor/tracker coordinates carried in its result. -/
theorem program_source (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) A)
    (before : State n KemSK ProviderState) :
    Prod.map id (embed materials) <$>
      (simulateQ (compiled setup codec route wire sign seed scalar candidate provider materials key) work).run before =
      (simulateQ (actual setup codec route wire sign seed scalar candidate provider key) work).run (embed materials before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ (embed materials)
    (query_source setup codec route wire sign seed scalar candidate provider materials key) work before

/-- The literal saved nested frontend/World/component closure is the complete warm source dictionary, with no supplied whole-program equality or successful-callback premise. -/
theorem literal_source (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) A)
    (before : State n KemSK ProviderState) :
    (fun result => (result.1.1, embed materials (result.1.2, result.2))) <$>
      (simulateQ (component RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider
          (fun slot => (materials slot).2)) work).run before.1)).run before.2 =
      (simulateQ (actual setup codec route wire sign seed scalar candidate provider key) work).run (embed materials before) := by
  let inner := RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider
    (fun slot => (materials slot).2)
  have same : ((component RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key).mapStateTBase inner).flattenStateT =
      compiled setup codec route wire sign seed scalar candidate provider materials key := rfl
  have natural := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
    (component RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key) inner work before.1 before.2
  rw [same] at natural
  have observed := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2)))) natural
  simp only [Functor.map_map, Prod.mk.eta, id_map'] at observed
  have mapped := congrArg (Functor.map (Prod.map id (embed materials))) observed
  have joined := mapped.trans (program_source setup codec route wire sign seed scalar candidate provider materials key work before)
  simpa only [inner, Functor.map_map, Prod.map, id_eq] using joined

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.literal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.literal_source
