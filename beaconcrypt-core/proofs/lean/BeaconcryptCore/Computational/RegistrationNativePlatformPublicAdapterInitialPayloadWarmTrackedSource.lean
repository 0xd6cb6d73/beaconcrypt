-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient
/-! The full actual unfiltered warm source dictionary preserves the private challenge bracket and actual returned demand-slot tracker. All native/monitor/parser/legacy coordinates carried in the continuation remain exact; only component publicInputs instrumentation is normalized. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource (component)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (Source)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}

abbrev Full (n : Nat) (KemSK ProviderState : Type) :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) × SourceState
abbrev Target (n : Nat) (KemSK ProviderState : Type) := Source n KemSK ProviderState × Tracker n

def embed (materials : Slot n → PqxdhDeploymentHiddenLayout.Material) (before : Full n KemSK ProviderState) : Target n KemSK ProviderState :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.embed materials (before.1.1, before.2), before.1.2)

variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (materials : Slot n → PqxdhDeploymentHiddenLayout.Material) (key : CtxKey)

noncomputable def compiled : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK)
    (StateT (Full n KemSK ProviderState) ProbComp) :=
  ((component RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key).mapStateTBase
    (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider
        (fun slot => (materials slot).2)))).flattenStateT

noncomputable def actual : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK)
    (StateT (Target n KemSK ProviderState) ProbComp) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler
    (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl

/-- An actual backend/World/CTX callback or private marker preserves the full source state and the same reply-dependent challenged-slot tracker. -/
theorem query_source (query : (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK).Domain)
    (before : Full n KemSK ProviderState) :
    Prod.map id (embed materials) <$> (compiled setup codec route wire sign seed scalar candidate provider materials key query).run before =
      (actual setup codec route wire sign seed scalar candidate provider key query).run (embed materials before) := by
  cases query with
  | inl query =>
    have current := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.query_source setup codec route wire sign seed scalar candidate provider
      materials key query (before.1.1, before.2)
    have tracked := congrArg (Functor.map (fun result => (result.1,
      (result.2, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.annotate query result.1 before.1.2)))) current
    simpa only [compiled, actual, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
      RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler,
      RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.compiled,
      StateT.run, StateT.mk, simulateQ_map, map_apply, Functor.map_map, Prod.map, id_eq, embed] using tracked
  | inr active =>
    simp only [compiled, actual, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
      RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler,
      StateT.run, StateT.mk, simulateQ_pure, pure_apply, map_pure, Prod.map, id_eq, embed]

/-- Every adaptive marked continuation retains the actual source dictionary, monitor/native values and total optional selected slot, including all failures and pre-demand refusals. -/
theorem program_source (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK) A)
    (before : Full n KemSK ProviderState) :
    Prod.map id (embed materials) <$>
      (simulateQ (compiled setup codec route wire sign seed scalar candidate provider materials key) work).run before =
      (simulateQ (actual setup codec route wire sign seed scalar candidate provider key) work).run (embed materials before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ (embed materials)
    (query_source setup codec route wire sign seed scalar candidate provider materials key) work before

/-- The literal nested current closure and private tracker compile to the complete warm source execution without erasing the challenged-slot receipt. -/
theorem literal_source (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK) A)
    (before : Full n KemSK ProviderState) :
    (fun result => (result.1.1, embed materials (result.1.2, result.2))) <$>
      (simulateQ (component RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler
          (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider
            (fun slot => (materials slot).2))) work).run before.1)).run before.2 =
      (simulateQ (actual setup codec route wire sign seed scalar candidate provider key) work).run (embed materials before) := by
  let inner := RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider
      (fun slot => (materials slot).2))
  have natural := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
    (component RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key) inner work before.1 before.2
  have observed := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2)))) natural
  simp only [Functor.map_map, Prod.mk.eta, id_map'] at observed
  have mapped := congrArg (Functor.map (Prod.map id (embed materials))) observed
  have joined := mapped.trans (program_source setup codec route wire sign seed scalar candidate provider materials key work before)
  simpa only [inner, compiled, Functor.map_map, Prod.map, id_eq] using joined

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.literal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.literal_source
