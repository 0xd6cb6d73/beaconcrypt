-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal

/-! Actual eager demand followed by the unfiltered source Server publication/install service keeps the same reached opaque/provider state and shared World/cache. No nonce or alias probability bound is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmService
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (Source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}



open BeaconcryptCore.Refinement
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice)
variable {P E : Type} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)



open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table actualDemand)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage (normalize)

omit primitive in
private theorem backend_normal (query : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK).Domain)
    (before : Source n KemSK ProviderState) :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.normalize <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual setup codec route wire sign seed scalar candidate provider query).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual setup codec route wire sign seed scalar candidate provider query).run before := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual,
    StateT.run, Functor.map_map, Prod.map, id_eq, RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.normalize,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.erase,
    RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase]
  rfl

omit primitive in
private theorem demand_query (message : RegistrationNativeRelatedFamily.Message) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual (n := n)
      setup codec route wire sign seed scalar candidate provider key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (.inl message)) =
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual setup codec route wire sign seed scalar candidate provider (.inr message) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual]

omit primitive in
private theorem stage_program {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual (n := n)
      setup codec route wire sign seed scalar candidate provider key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage work)) =
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual (n := n)
      setup codec route wire sign seed scalar candidate provider key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work) := by
  have same : simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage work) =
      simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage (KemSK := KemSK)) work := by
    rw [← QueryImpl.simulateQ_compose]
    apply congrArg (fun handler => simulateQ handler work)
    funext query
    simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server]
  rw [same]

variable (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

noncomputable def native (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : RegistrationNativeRelatedFamily.Message) (localState : PublicState P × Bool)
    (before : Source n KemSK ProviderState) : ProbComp
      (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8)) ×
        ((PublicState P × Bool) × (RegistrationNativeSelectiveHiddenInterpreter.State n KemSK ProviderState ×
          (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n × CtxRO.QueryCache)))) := do
  let found ← (actualDemand setup codec route wire sign seed scalar candidate provider message).run before
  match found.1 with
  | none => pure (.ok (.Err control), (localState, view found.2))
  | some selected =>
    (fun result => (result.1, ((result.2.1, localState.2), (found.2.1, result.2.2)))) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate
        RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.realEffects
        (RegistrationNativePlatformServerRestrictedService.branch setup.source keyView failure allocation erased helper sign writer control initial selected)).run
          (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.publicProject (localState.1, found.2.2))

/-- The literal warm eager material request and complete following source publication/install service are composed on the same actual state, without a successful demand or freshness premise. -/
theorem source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (reserve : StateT P ProbComp Bool) (selectedSlot : Nat) (knownKeys : Nat → CtxKey)
    (nonces : Slot n → CtxNonce) (placeholder : ratchet.RatchetMaterial)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : RegistrationNativeRelatedFamily.Message) (localState : PublicState P × Bool)
    (before : State n KemSK ProviderState) :
    (fun result => (result.1.1, (result.1.2, view result.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual
        setup codec route wire sign seed scalar candidate provider key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server
          (((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target setup.source keyView failure allocation erased helper sign writer reserve
            selectedSlot knownKeys placeholder) (.service control initial message)).run localState))).run
              (embed (table selectedSlot key knownKeys nonces) before) =
      native setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer
        control initial message localState (embed (table selectedSlot key knownKeys nonces) before) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target native
  simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_spec_query,
    demand_query, pure_bind, map_bind, bind_assoc]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.source_demand
    setup codec route wire sign seed scalar candidate provider selectedSlot key knownKeys nonces message before]
  simp only [bind_map_left]
  have normalized := backend_normal setup codec route wire sign seed scalar candidate provider (.inr message)
    (embed (table selectedSlot key knownKeys nonces) before)
  conv_lhs => rw [← normalized]
  conv_rhs => rw [← normalized]
  simp only [bind_map_left]
  apply bind_congr
  rintro ⟨choice, after⟩
  dsimp only [Prod.map, id_eq]
  cases choice with
  | none =>
    simp only [Option.map_none, StateT.run_pure, simulateQ_pure, map_pure]
  | some choice =>
    simp only [Option.map_some, RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage,
      StateT.run, stage_program]
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer.dispatch_native
      setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer
      converted length selectedSlot knownKeys control initial placeholder choice localState after
    convert actual using 1 <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmService.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmService.source
