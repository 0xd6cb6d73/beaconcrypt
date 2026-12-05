-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmEnvironment
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService

/-! The literal corrected Finish material branch runs in the same reached warm dictionary as Build. All owner/application and World/cache outcomes are retained; the named private request-journal projection and source component observer remain explicit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishService
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (Source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage (normalize)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (project world)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete (localView restoreChoice)
variable {n : Nat} {ι KemSK ProviderState Reader Response Auxiliary : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table actualDemand)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete (LocalResult)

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

private theorem demand_query (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes) (message : RegistrationNativeRelatedFamily.Message) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual (n := n)
      setup codec route wire sign seed scalar candidate provider key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ordinaryScalar (.inr (.inl message))) =
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.actual setup codec route wire sign seed scalar candidate provider (.inr message) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual]

private theorem stage_program {X : Type} (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X) :
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual (n := n)
      setup codec route wire sign seed scalar candidate provider key)
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ordinaryScalar)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage work)) =
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual (n := n)
      setup codec route wire sign seed scalar candidate provider key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work) := by
  have same : simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ordinaryScalar)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage work) =
      simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage (KemSK := KemSK)) work := by
    rw [← QueryImpl.simulateQ_compose]
    apply congrArg (fun handler => simulateQ handler work)
    funext query
    simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.stage,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server]
  rw [same]

noncomputable def native {mldsa : RegistrationNativeMldsa.Source}
    (owner current : SelectedOwner mldsa) (ready : RegistrationBeaconReferenceRoot.Ready)
    (env : EnvState Auxiliary) (before : Source n KemSK ProviderState) : ProbComp
      (LocalResult mldsa Auxiliary × RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.View n KemSK ProviderState) := do
  let found ← (actualDemand setup codec route wire sign seed scalar candidate provider ready.reference).run before
  let work : RegistrationNativePlatformBeaconMaterialFrontend.M mldsa Auxiliary (OracleComp (EnvEffects n)) (RustM (Option Pqxdh.Bytes)) := match found.1 with
    | none => RegistrationNativePlatformBeaconMaterialFrontend.abort (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner *> pure (.ok none)
    | some choice => RegistrationNativePlatformBeaconMaterialFrontend.chosen setup.source wire.frameWrite
        (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner ready choice
  (fun result => (localView result.1,(found.2.1,result.2))) <$>
    (simulateQ world ((work.run current).run env)).run (project found.2.2)

/-- The same actual eager material request is joined to every complete corrected Finish continuation, including material refusal and all source opening/installer outcomes. -/
theorem source {mldsa : RegistrationNativeMldsa.Source}
    (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (nonces : Slot n → CtxNonce)
    (owner current : SelectedOwner mldsa) (ready : RegistrationBeaconReferenceRoot.Ready)
    (env : EnvState Auxiliary) (before : State n KemSK ProviderState) :
    Prod.map localView view <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ordinaryScalar)
          (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete setup.source wire.frameWrite selectedSlot knownKeys owner ready).run current).run env))).run
        (embed (table selectedSlot key knownKeys nonces) before) =
      native setup codec route wire sign seed scalar candidate provider owner current ready env (embed (table selectedSlot key knownKeys nonces) before) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete native
  simp only [StateT.run_bind, StateT.run_lift, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.demand,
    simulateQ_bind, simulateQ_spec_query, pure_bind, map_bind, bind_assoc]
  rw [demand_query setup codec route wire sign seed scalar candidate provider key ordinaryScalar ready.reference]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.source_demand
    setup codec route wire sign seed scalar candidate provider selectedSlot key knownKeys nonces ready.reference before]
  simp only [bind_map_left]
  have normalized := backend_normal setup codec route wire sign seed scalar candidate provider (.inr ready.reference)
    (embed (table selectedSlot key knownKeys nonces) before)
  conv_lhs => rw [← normalized]
  conv_rhs => rw [← normalized]
  simp only [bind_map_left]
  apply bind_congr
  rintro ⟨choice, after⟩
  dsimp only [Prod.map, id_eq]
  cases choice with
  | none =>
    let work := (((RegistrationNativePlatformBeaconMaterialFrontend.abort
      (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner *> pure (.ok none : RustM (Option Pqxdh.Bytes))).run current).run env)
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmEnvironment.source
      setup codec route wire sign seed scalar candidate provider key work after
    have observed := congrArg (Functor.map (Prod.map localView id)) actual
    simp only [work, Option.map_none, RegistrationNativePlatformBeaconMaterialFrontend.abort,
      seqRight_eq, bind_pure_comp, Functor.map_map,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.environment,
      RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.normalize,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.erase,
      RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase, project,
      Prod.map, id_eq] at observed ⊢
    convert observed using 1; rfl
  | some choice =>
    simp only [Option.map_some, StateT.run, stage_program]
    have actual := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmFinish.branch_native
      setup codec route wire sign seed scalar candidate provider key owner current ready selectedSlot knownKeys choice env after
    convert actual using 1 <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishService.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishService.source
