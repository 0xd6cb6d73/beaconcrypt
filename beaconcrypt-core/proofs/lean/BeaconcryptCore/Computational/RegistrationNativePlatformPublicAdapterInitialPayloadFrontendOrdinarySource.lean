-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicMaterialCaps
import BeaconcryptCore.Computational.RegistrationNativePlatformSelectiveEntropyBackend
/-! Current nonmaterial frontend callbacks retain the literal selective backend and canonical source World. The zero-material bill is derived from the current callback compiler when this local transport is instantiated; it is not a restriction on adaptive public adversaries. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot WorldSpec)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution (restore)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}

abbrev OriginalSpec (n : Nat) (KemSK : Type) := RegistrationNativePlatformPublicFrontend.Spec n KemSK
abbrev State (n : Nat) (KemSK ProviderState : Type) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × SourceState
abbrev View (n : Nat) (KemSK ProviderState : Type) :=
  RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState ×
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n × CtxRO.QueryCache)

def project (materials : Slot n → PqxdhDeploymentHiddenLayout.Material) (before : State n KemSK ProviderState) :
    View n KemSK ProviderState :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials before.1.1,
    (before.1.2, before.2.cache))

private theorem original (query : (RegistrationNativePublicFrontend.Spec n KemSK).Domain)
    (free : ¬ RegistrationNativePublicCaps.IsDemand query) :
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.original query =
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend (.inl ⟨query, free⟩) := by
  rcases query with (message | (message | common) | kem) | record
  · rfl
  · exact (free trivial).elim
  · cases common <;> rfl
  · rfl
  · rfl

variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (materials : Slot n → PqxdhDeploymentHiddenLayout.Material) (key : CtxKey)

noncomputable def compiled : QueryImpl (OriginalSpec n KemSK) (StateT (State n KemSK ProviderState) ProbComp) :=
  fun query before => (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider
        (fun slot => (materials slot).2)) (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower query)).run before.1)).run before.2

noncomputable def actual : QueryImpl (OriginalSpec n KemSK) (StateT (View n KemSK ProviderState) ProbComp) :=
  fun query before => (fun result => (result.1.1, (result.1.2,
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase result.2, result.2.primitive.2)))) <$>
    (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route)
      ((RegistrationNativePlatformSelectiveEntropyBackend.handler setup wire sign seed scalar candidate provider query).run before.1)).run
        (restore before.2.1 before.2.2)

/-- Every literal nonmaterial backend callback has the same source reply, complete opaque/provider/receipt state and retained World ledger/cache. -/
theorem query_source (query : (OriginalSpec n KemSK).Domain)
    (free : ¬ RegistrationNativePlatformPublicMaterialLocal.IsDemand query) (before : State n KemSK ProviderState) :
    Prod.map id (project materials) <$>
      (compiled setup codec route wire sign seed scalar candidate provider materials key query).run before =
      (actual setup codec route wire sign seed scalar candidate provider query).run (project materials before) := by
  cases query with
  | inl query =>
    have allowed : ¬ RegistrationNativePublicCaps.IsDemand query := free
    have source := RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend_source setup codec route wire sign seed scalar candidate provider
      materials (.inl ⟨query, allowed⟩) before.1.1 (restore before.1.2 before.2.cache) before.2 key
    simp only [compiled, actual, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower, original query allowed,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.restore,
      RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.actual,
      RegistrationNativePlatformSelectiveEntropyBackend.handler, StateT.run, project, Functor.map_map, Prod.map, id_eq] at source ⊢
    convert source using 1 <;> rfl
  | inr coin =>
    have source := RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client_source setup codec key
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode route
      (PqxdhRecordLiftInterface.coinLift coin : OracleComp (WorldSpec n) _)
      (restore before.1.2 before.2.cache) before.2
    simp only [compiled, actual, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world, PqxdhRecordLiftInterface.coinLift,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.world,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.restore,
      RegistrationNativePlatformSelectiveEntropyBackend.handler,
      StateT.run, simulateQ_map, Functor.map_map, Prod.map, id_eq, project] at source ⊢
    have mapped := congrArg (Functor.map (fun result => (result.1,
      (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials before.1.1, result.2)))) source
    convert mapped using 1 <;> rfl

/-- Arbitrary adaptive nonmaterial source programs preserve the complete eager service, protocol World ledger and cache after the actual masked closure. -/
theorem program_source (work : OracleComp (OriginalSpec n KemSK) A)
    (bounded : work.IsQueryBoundP (RegistrationNativePlatformPublicMaterialLocal.IsDemand (n := n) (KemSK := KemSK)) 0)
    (before : State n KemSK ProviderState) :
    Prod.map id (project materials) <$>
      (simulateQ (compiled setup codec route wire sign seed scalar candidate provider materials key) work).run before =
      (simulateQ (actual setup codec route wire sign seed scalar candidate provider) work).run (project materials before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map, id_eq]
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    have free := bounded.1.resolve_right (Nat.not_lt_zero _)
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [← query_source setup codec route wire sign seed scalar candidate provider materials key query free before]
    simp only [bind_map_left, Prod.map, id_eq]
    apply bind_congr
    intro result
    exact ih result.1 (by simpa only [ite_eq_right free] using bounded.2 result.1) result.2

/-- The saved concrete lower/closure/source stack is the literal flattened query interpreter, on every adaptive program and full private component state. -/
theorem interpretation (work : OracleComp (OriginalSpec n KemSK) A) (before : State n KemSK ProviderState) :
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider
          (fun slot => (materials slot).2))
          (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower work)).run before.1)).run before.2 =
      (simulateQ (compiled setup codec route wire sign seed scalar candidate provider materials key) work).run before := by
  let inner := RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider
    (fun slot => (materials slot).2) ∘ₛ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower
  have same : ((sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key).mapStateTBase inner).flattenStateT =
      compiled setup codec route wire sign seed scalar candidate provider materials key := rfl
  have natural := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
    (sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key) inner work before.1 before.2
  rw [same] at natural
  have observed := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2)))) natural
  simpa only [inner, QueryImpl.simulateQ_compose, Functor.map_map, Prod.mk.eta, id_map'] using observed

variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable {P E : Type}

/-- Actual current callbacks other than Build/Finish have the complete literal selective source execution. Their zero material-demand fact follows internally from the current compiler's bill, retaining every callback result and platform/frontend field. -/
theorem callback_source (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (ordinary : ¬ RegistrationNativePublicCaps.IsMaterial query)
    (front : RegistrationNativePlatformPublicFrontend.State mldsa P) (before : State n KemSK ProviderState) :
    (fun result => (result.1.1, project materials (result.1.2, result.2))) <$>
      (simulateQ (sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider
          (fun slot => (materials slot).2))
          (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower
            ((RegistrationNativePlatformPublicFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey view failure allocation
              reserveRegistration reservePeer reserveFrame erased helper writer query).run front))).run before.1)).run before.2 =
      (simulateQ (actual setup codec route wire sign seed scalar candidate provider)
        ((RegistrationNativePlatformPublicFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer query).run front)).run (project materials before) := by
  let work := ((RegistrationNativePlatformPublicFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer query).run front : OracleComp (OriginalSpec n KemSK) _)
  have bill := RegistrationNativePlatformPublicMaterialCaps.handler_bound (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer query front
  have bounded : work.IsQueryBoundP (RegistrationNativePlatformPublicMaterialLocal.IsDemand (n := n) (KemSK := KemSK)) 0 := by
    simpa only [ite_eq_right ordinary] using bill
  have source := program_source setup codec route wire sign seed scalar candidate provider materials key work bounded before
  rw [← interpretation setup codec route wire sign seed scalar candidate provider materials key work before] at source
  simpa only [Functor.map_map, Prod.map, id_eq, work] using source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.interpretation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.interpretation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.callback_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.callback_source
