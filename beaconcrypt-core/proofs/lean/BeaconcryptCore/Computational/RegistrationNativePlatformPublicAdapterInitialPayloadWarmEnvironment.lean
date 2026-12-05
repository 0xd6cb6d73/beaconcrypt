-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmFinish

/-! The literal corrected Finish material branch runs in the same reached warm dictionary as Build. All owner/application and World/cache outcomes are retained; the named private request-journal projection and source component observer remain explicit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmEnvironment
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

/-- Every actual abort/installer/environment program runs in the same reached warm source World/cache, leaving the complete opaque backend unchanged. -/
theorem source {A : Type} (work : OracleComp (EnvEffects n) A) (before : Source n KemSK ProviderState) :
    Prod.map id view <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage
          (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment work))).run (normalize before) =
    (fun result => (result.1,(before.1,result.2))) <$>
      (simulateQ world work).run (project before.2) := by
  have warm := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.literal_source
    setup codec route wire sign seed scalar candidate provider key
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment work) before
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.raw_program] at warm
  have observed := congrArg (Functor.map (Prod.map id view)) warm
  have native := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredFinishComplete.environment_source
    setup.source.crypto key work before.2
  have included := congrArg (Functor.map (fun result => (result.1,(before.1,result.2)))) native
  trans (fun result => (result.1,(before.1,project result.2))) <$>
    (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment work)).run before.2
  · simpa only [Functor.map_map, view, RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.normalize, Prod.map, id_eq,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.erase,
      RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase, project] using observed
  · simpa only [Functor.map_map, Prod.map, id_eq] using included

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmEnvironment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmEnvironment.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmEnvironment.source
