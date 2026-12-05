-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishDispatch
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer

/-! The literal corrected Finish material branch runs in the same reached warm dictionary as Build. All owner/application and World/cache outcomes are retained; the named private request-journal projection and source component observer remain explicit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmFinish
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

/-- The actual warm source dictionary executes the original corrected source Finish branch with the same opaque backend and shared World/cache, on every native outcome. -/
theorem branch_native {mldsa : RegistrationNativeMldsa.Source}
    (owner current : SelectedOwner mldsa) (ready : RegistrationBeaconReferenceRoot.Ready)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n)
    (env : EnvState Auxiliary) (before : Source n KemSK ProviderState) :
    Prod.map localView view <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage
          (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch setup.source wire.frameWrite selectedSlot knownKeys owner ready choice).run current).run env))).run
        (normalize before) =
    (fun result => (localView result.1, (before.1,result.2))) <$>
      (simulateQ world
        (((RegistrationNativePlatformBeaconMaterialFrontend.chosen setup.source wire.frameWrite
          (QueryImpl.ofLift (EnvEffects n) (OracleComp (EnvEffects n))) owner ready
            (restoreChoice key selectedSlot knownKeys choice)).run current).run env)).run (project before.2) := by
  let work := (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch setup.source wire.frameWrite selectedSlot knownKeys owner ready choice).run current).run env)
  have warm := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.literal_source
    setup codec route wire sign seed scalar candidate provider key work before
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.raw_program] at warm
  have observed := congrArg (Functor.map (Prod.map localView view)) warm
  have native := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishDispatch.branch_native
    setup.source wire.frameWrite owner current ready selectedSlot knownKeys choice key env before.2
  have included := congrArg (Functor.map (fun result => (result.1,(before.1,result.2)))) native
  trans (fun result => (localView result.1,(before.1,project result.2))) <$>
    (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key) work).run before.2
  · simpa only [Functor.map_map, view, RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.normalize, Prod.map, id_eq,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.erase,
      RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase, project] using observed
  · simpa only [Functor.map_map, Prod.map, id_eq] using included

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmFinish.branch_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmFinish.branch_native
