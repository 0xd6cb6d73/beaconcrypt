-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace

/-! Actual Build demand metadata is installed with the literal current frontend response/state update. The auxiliary-state generality is only a pure tuple update; both executable observers use concrete current masked and native source states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace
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
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer (NativeState)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries (ActualState project target controller)

variable (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool) (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (placeholder : ratchet.RatchetMaterial)

open RegistrationNativeRelatedFamily (Message)
private abbrev ServiceResult :=
  RegistrationNativePlatformServerMaterialFrontend.Result (alloc.vec.Vec U8) × RegistrationServerMaterialFrontend.State
variable (mldsa : RegistrationNativeMldsa.Source)

def install {S : Type} (front : RegistrationNativePublicFrontend.State mldsa)
    (result : (ServiceResult × List Message) × ((PublicState P × Bool) × S)) :
    ((RustM (Option (U64 × Pqxdh.Bytes)) × List Message) ×
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × S)) :=
  ((RegistrationNativePlatformPublicFrontend.responseBytes result.1.1.1, result.1.2),
    ((({ front with server := result.1.1.2, environment := { front.environment with receipts := result.2.1.1.1, recordRequests := [] } },
      result.2.1.1.2), result.2.1.2), result.2.2))

omit primitive in
private theorem install_project {S T : Type} (projectState : S → T) (front : RegistrationNativePublicFrontend.State mldsa)
    (result : (ServiceResult × List Message) × ((PublicState P × Bool) × S)) :
    Prod.map id (Prod.map id projectState) (install mldsa front result) =
      install mldsa front (Prod.map id (Prod.map id projectState) result) := rfl

omit primitive in
private theorem install_drop (front : RegistrationNativePublicFrontend.State mldsa)
    (result : (ServiceResult × List Message) × NativeState n KemSK ProviderState P) :
    Prod.map Prod.fst id (install mldsa front result) =
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.install front (result.1.1, result.2) := rfl

noncomputable def maskedBuild (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) :=
  install mldsa before.1.1.1 <$>
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.maskedObserved
      setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder
      ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.server)
      (((before.1.1.1.environment.receipts, before.1.1.2), before.1.2), before.2)

noncomputable def nativeBuild (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa) :=
  install mldsa before.1.1.1 <$>
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.nativeObserved
      setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve
      ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.server)
      (((before.1.1.1.environment.receipts, before.1.1.2), before.1.2), before.2)

/-- The literal actual Build SDK program retains its demand log and complete frontend/runtime source projection. -/
theorem build_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) (handle : Nat) (application : Option (Slice U8))
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.project <$>
      maskedBuild setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa
        handle application (localState, embed (table selectedSlot key knownKeys nonces) before) =
    nativeBuild setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve mldsa
      handle application (RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.project
        (localState, embed (table selectedSlot key knownKeys nonces) before)) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.program_source
    setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder
    converted length nonces ((RegistrationNativePlatformServerFrontendProgram.program handle application).run localState.1.1.server)
    ((localState.1.1.environment.receipts, localState.1.2), localState.2) before
  have installed := congrArg (Functor.map (install mldsa localState.1.1)) actual
  simpa only [maskedBuild, nativeBuild, Functor.map_map, RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.project,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.project, install, Prod.map_def, id_eq] using installed

omit primitive in
private theorem request_erases {S X : Type}
    (implementation : QueryImpl RegistrationNativePlatformServerFrontendProgram.Spec (StateT S ProbComp))
    (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X) (before : S) :
    Prod.map Prod.fst id <$>
      (simulateQ implementation (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog.requestLog work)).run before =
      (simulateQ implementation work).run before := by
  have same := congrArg (fun tree => (simulateQ implementation tree).run before)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog.requestLog_erases work)
  simpa only [simulateQ_map, StateT.run_map, Prod.map_def, id_eq] using same

/-- Dropping only Build demand metadata recovers the existing actual native Build callback and its complete runtime state. -/
theorem native_erases (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa) :
    Prod.map Prod.fst id <$>
      nativeBuild setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve mldsa handle application before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.native setup codec route wire sign seed scalar candidate provider
        keyView failure allocation erased helper writer reserve mldsa handle application).run before := by
  unfold nativeBuild RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.native
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.native_source]
  have erasedRun := request_erases
    (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target (n := n) setup codec route wire sign seed scalar candidate provider
      keyView failure allocation erased helper writer reserve)
    ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.server)
    (((before.1.1.1.environment.receipts, before.1.1.2), before.1.2), before.2)
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.program_source setup codec route wire sign seed scalar candidate provider
    keyView failure allocation erased helper writer reserve
    ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.server)
    (((before.1.1.1.environment.receipts, before.1.1.2), before.1.2), before.2)] at erasedRun
  have installed := congrArg (Functor.map (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.install before.1.1.1)) erasedRun
  simpa only [Functor.map_map, StateT.run, Prod.map_def, id_eq, install,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.install] using installed

private def installBare {S : Type} (front : RegistrationNativePublicFrontend.State mldsa)
    (result : ServiceResult × ((PublicState P × Bool) × S)) :
    RustM (Option (U64 × Pqxdh.Bytes)) × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × S) :=
  (RegistrationNativePlatformPublicFrontend.responseBytes result.1.1,
    ((({ front with server := result.1.2, environment := { front.environment with receipts := result.2.1.1.1, recordRequests := [] } },
      result.2.1.1.2), result.2.1.2), result.2.2))

omit primitive in
private theorem install_bare {S : Type} (front : RegistrationNativePublicFrontend.State mldsa)
    (result : (ServiceResult × List Message) × ((PublicState P × Bool) × S)) :
    Prod.map Prod.fst id (install mldsa front result) = installBare mldsa front (result.1.1, result.2) := rfl

local notation "warmTarget" => RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.target (n := n)
  setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder

omit primitive in
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := bind_pure_comp _ _

private theorem masked_original (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) :
    (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build setup mldsa sign keyView failure allocation reserve erased helper writer
        selectedSlot knownKeys placeholder handle application)).run before =
      installBare mldsa before.1.1.1 <$>
        (simulateQ warmTarget ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.server)).run
          (((before.1.1.1.environment.receipts, before.1.1.2), before.1.2), before.2) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.stage_program_source
    setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder
    ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.server)
    ((before.1.1.1.environment.receipts, before.1.1.2), before.1.2) before.2
  have installed := congrArg (Functor.map
    (fun result : (ServiceResult × (PublicState P × Bool)) × Source n KemSK ProviderState =>
      installBare mldsa before.1.1.1 (result.1.1, (result.1.2, result.2)))) actual
  unfold evaluate RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build
    RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.build installBare
  simpa only [StateT.run, simulateQ_map, map_apply, Functor.map_map,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.stageDictionary,
    QueryImpl.simulateQ_compose, installBare, Prod.map_def, id_eq, Prod.mk.eta] using installed


/-- Dropping only Build demand metadata recovers the actual unfiltered masked frontend callback and its complete source state. -/
theorem masked_erases (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) :
    Prod.map Prod.fst id <$>
      maskedBuild setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa
        handle application before =
    (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build setup mldsa sign keyView failure allocation reserve erased helper writer
        selectedSlot knownKeys placeholder handle application)).run before := by
  unfold maskedBuild
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.masked_source,
    masked_original setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa
      handle application before]
  have erasedRun := request_erases warmTarget
    ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.server)
    (((before.1.1.1.environment.receipts, before.1.1.2), before.1.2), before.2)
  have installed := congrArg (Functor.map (installBare mldsa before.1.1.1)) erasedRun
  simpa only [Functor.map_map, Prod.map_def, id_eq, install, installBare] using installed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.maskedBuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.maskedBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.nativeBuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.nativeBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.build_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.native_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.native_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.masked_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.masked_erases
