-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer

/-! Public Server SDK prefix effects use the same actual warm dictionary, native backend, platform state and shared World/cache. No private component query or nonce-freshness premise is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicEffects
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
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (publicProject realEffects)

omit primitive in
private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

omit primitive in
private theorem lower_native (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A)
    (before : PublicState P × RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.State n) :
    Prod.map id publicProject <$>
      (evaluate (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work)).run before =
      (evaluate realEffects work).run (publicProject before) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects.lower_source]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.lower_source
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key work before

omit primitive in
/-- All original pin/reservation/occupancy prefix effects retain the full local platform/signing state and actual backend beside the same shared World/cache. -/
theorem source (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A)
    (localState : PublicState P × Bool) (before : Source n KemSK ProviderState) :
    (fun result => (result.1.1, (result.1.2, view result.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual
        setup codec route wire sign seed scalar candidate provider key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage
          ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain
            (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work)).run localState))).run
              (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.normalize before) =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.effects work).run (localState, view before) := by
  have warm := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.state_source
    setup codec route wire sign seed scalar candidate provider key
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work)) localState before
  have observed := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, view result.2)))) warm
  have native := lower_native setup key work (localState.1,before.2)
  have included := congrArg (Functor.map (fun result => (result.1,
    ((result.2.1,localState.2),(before.1,result.2.2))))) native
  trans (fun result => (result.1.1, (result.1.2, (before.1,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.project result.2)))) <$>
      (simulateQ (implementation RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain
          (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work)).run localState)).run before.2
  · simpa only [Functor.map_map, view, RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.erase,
      RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.project] using observed
  · simpa only [Functor.map_map, RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.effects,
      evaluate, RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain, StateT.run, simulateQ_map, map_apply, view, Prod.map, id_eq,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.publicProject,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.project] using included

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicEffects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicEffects.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicEffects.source
