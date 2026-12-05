-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower

/-! The same actual warm dictionary implements every source SDK leaf. Its same-run embedding is maintained internally; the native projection retains all local platform, provider/backend, World and common cache coordinates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource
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
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State Source embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeService (View)

abbrev ActualState (n : Nat) (KemSK ProviderState P : Type) (mldsa : RegistrationNativeMldsa.Source) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState
abbrev State (n : Nat) (KemSK ProviderState P : Type) (mldsa : RegistrationNativeMldsa.Source) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × View n KemSK ProviderState

def project {mldsa : RegistrationNativeMldsa.Source} (before : ActualState n KemSK ProviderState P mldsa) : State n KemSK ProviderState P mldsa :=
  (before.1,view before.2)

omit primitive in
private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

variable (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

noncomputable def native (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    StateT (State n KemSK ProviderState P mldsa) ProbComp (RegistrationNativeRawAdapter.TypedSpec.Range query) := fun before =>
  (fun result => (result.1.1, ((result.1.2,before.1.2),result.2))) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicDictionary.native setup codec route wire sign seed scalar candidate provider key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.lower
        ((RegistrationNativePlatformPublicFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
          keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1.1))).run before.2

/-- Every unchanged callback is the literal original current frontend under the same native/provider/World/cache dictionary; full platform/receipt outcomes and the earlier private stop remain intact. -/
theorem source (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : Source n KemSK ProviderState) :
    Prod.map id project <$>
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
          keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query)).run (localState,before) =
      (native setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (project (localState,before)) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmPublicLower.program_source setup codec route wire sign seed scalar candidate provider key
    ((RegistrationNativePlatformPublicFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
      keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run localState.1) before
  have observed := congrArg (Functor.map (fun result => (result.1.1, ((result.1.2,localState.2),result.2)))) actual
  simpa only [native, evaluate, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other,
    StateT.run, map_apply, simulateQ_map, Functor.map_map, project, Prod.map, id_eq] using observed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.source
