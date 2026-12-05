-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmEnvironment
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower

/-! The complete corrected Finish materialization has an exact native dictionary over the same backend, World and shared cache. Its source equality erases only unused operational component history and the previously named private record-request instrumentation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeFinish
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

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService (View demand)

noncomputable def complete {mldsa : RegistrationNativeMldsa.Source}
    (owner current : SelectedOwner mldsa) (ready : RegistrationBeaconReferenceRoot.Ready)
    (env : EnvState Auxiliary) : StateT (View n KemSK ProviderState) ProbComp (LocalResult mldsa Auxiliary) := fun before => do
  let found ← (demand setup codec route wire sign seed scalar candidate provider ready.reference).run before
  let work : RegistrationNativePlatformBeaconMaterialFrontend.M mldsa Auxiliary (OracleComp (EnvEffects n)) (RustM (Option Pqxdh.Bytes)) := match found.1 with
    | none => RegistrationNativePlatformBeaconMaterialFrontend.abort (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner *> pure (.ok none)
    | some choice => RegistrationNativePlatformBeaconMaterialFrontend.chosen setup.source wire.frameWrite
        (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner ready choice
  (fun result => (localView result.1,(found.2.1,result.2))) <$>
    (simulateQ world ((work.run current).run env)).run found.2.2

/-- Complete native Finish materialization reads no selected component history; its complete protocol/backend/World/cache view is exact. -/
theorem complete_source {mldsa : RegistrationNativeMldsa.Source}
    (owner current : SelectedOwner mldsa) (ready : RegistrationBeaconReferenceRoot.Ready)
    (env : EnvState Auxiliary) (before : Source n KemSK ProviderState) :
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishService.native setup codec route wire sign seed scalar candidate provider
      owner current ready env before =
      (complete setup codec route wire sign seed scalar candidate provider owner current ready env).run (view before) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishService.native complete
  have factored := RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService.demand_source setup codec route wire sign seed scalar candidate provider ready.reference before
  dsimp only [StateT.run] at factored ⊢
  rw [← factored]
  simp only [bind_map_left]
  apply bind_congr
  rintro ⟨choice, after⟩
  cases choice <;> rfl

/-- The literal selected/known Finish continuation runs against exactly the same full eager material service and native source dictionary. -/
theorem stage_source {mldsa : RegistrationNativeMldsa.Source}
    (ordinaryScalar : Option PqxdhJointGapDh.ScalarBytes)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (nonces : Slot n → CtxNonce)
    (owner current : SelectedOwner mldsa) (ready : RegistrationBeaconReferenceRoot.Ready)
    (env : EnvState Auxiliary) (before : State n KemSK ProviderState) :
    Prod.map localView view <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ordinaryScalar)
          (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete setup.source wire.frameWrite selectedSlot knownKeys owner ready).run current).run env))).run
        (embed (table selectedSlot key knownKeys nonces) before) =
      (complete setup codec route wire sign seed scalar candidate provider owner current ready env).run
        (view (embed (table selectedSlot key knownKeys nonces) before)) := by
  exact (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFinishService.source setup codec route wire sign seed scalar candidate provider key
    ordinaryScalar selectedSlot knownKeys nonces owner current ready env before).trans
      (complete_source setup codec route wire sign seed scalar candidate provider owner current ready env _)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeFinish.complete_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeFinish.complete_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeFinish.stage_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeFinish.stage_source
