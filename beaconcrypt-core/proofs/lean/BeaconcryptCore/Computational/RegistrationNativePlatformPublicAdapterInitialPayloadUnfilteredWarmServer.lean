-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerDispatch

/-! The actual eager warm source dictionary runs the complete unfiltered native Server publication/install dispatch on the same reached opaque backend and shared World/cache. This local source-stage bridge has no nonce-freshness premise and supplies no nonce/alias probability bound or whole-frontend equality. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer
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

def view (before : Source n KemSK ProviderState) :=
  (before.1, (before.2.1, before.2.2.cache))

/-- The literal warm source Server dispatch preserves the same reached provider/opaque backend and all native signing/platform outcomes while projecting only the operational component journal for the native observer. -/
theorem dispatch_native
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (choice : Choice n)
    (localState : PublicState P × Bool) (before : Source n KemSK ProviderState) :
    (fun result => (result.1.1, (result.1.2, view result.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual
        setup codec route wire sign seed scalar candidate provider key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage
          ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch setup.source keyView failure allocation erased helper sign writer
            selectedSlot knownKeys control initial placeholder choice).run localState))).run
              (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.normalize before) =
      (fun result => (result.1, ((result.2.1, localState.2), (before.1, result.2.2)))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate
          RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.realEffects
          (RegistrationNativePlatformServerRestrictedService.branch setup.source keyView failure allocation erased helper sign writer control initial
            (RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice key selectedSlot knownKeys choice))).run
              (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.publicProject (localState.1, before.2)) := by
  have warm := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmStage.state_source
    setup codec route wire sign seed scalar candidate provider key
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch setup.source keyView failure allocation erased helper sign writer
      selectedSlot knownKeys control initial placeholder choice) localState before
  have observed := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, view result.2)))) warm
  have native := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerDispatch.dispatch_native
    setup.source keyView failure allocation erased helper sign writer converted length
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode selectedSlot knownKeys control initial placeholder choice key (localState, before.2)
  have included := congrArg (Functor.map (fun result => (result.1, (result.2.1, (before.1, result.2.2))))) native
  trans (fun result => (result.1.1, (result.1.2, (before.1,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.project result.2)))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter.implementation
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch setup.source keyView failure allocation erased helper sign writer
          selectedSlot knownKeys control initial placeholder choice).run localState)).run before.2
  · simpa only [Functor.map_map, view, RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource.erase,
      RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.project] using observed
  · simpa only [Functor.map_map, RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate,
      StateT.run, RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.publicProject] using included

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer.dispatch_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer.dispatch_native
