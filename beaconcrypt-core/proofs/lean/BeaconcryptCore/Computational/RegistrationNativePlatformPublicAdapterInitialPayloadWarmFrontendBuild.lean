-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource

/-! The same actual warm dictionary implements every source SDK leaf. Its same-run embedding is maintained internally; the native projection retains all local platform, provider/backend, World and common cache coordinates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild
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

variable (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool) (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (placeholder : ratchet.RatchetMaterial)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource (project)

omit primitive in
private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

def install {mldsa : RegistrationNativeMldsa.Source} (before : RegistrationNativePublicFrontend.State mldsa)
    (result : (RegistrationNativePlatformServerMaterialFrontend.Result (alloc.vec.Vec U8) × RegistrationServerMaterialFrontend.State) ×
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.NativeState n KemSK ProviderState P) :=
  (RegistrationNativePlatformPublicFrontend.responseBytes result.1.1,
    ((({ before with server := result.1.2, environment := { before.environment with receipts := result.2.1.1.1, recordRequests := [] } },result.2.1.1.2),result.2.1.2),result.2.2))

noncomputable def native (mldsa : RegistrationNativeMldsa.Source) (handle : Nat) (application : Option (Slice U8)) :
    StateT (RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa) ProbComp
      (RustM (Option (U64 × Pqxdh.Bytes))) := fun before =>
  install before.1.1.1 <$>
    (RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.evaluateNative setup codec route wire sign seed scalar candidate provider
      (simulateQ (RegistrationNativePlatformServerFrontendCompiler.target setup.source keyView failure allocation erased helper sign writer reserve)
        ((RegistrationNativePlatformServerFrontendProgram.program handle application).run before.1.1.1.server))).run
      (((before.1.1.1.environment.receipts,before.1.1.2),before.1.2),before.2)

/-- Literal frontend Build updates the same actual Server/control and receipts while preserving every other native field, platform state, private stop and shared World/cache. -/
theorem source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) (mldsa : RegistrationNativeMldsa.Source)
    (handle : Nat) (application : Option (Slice U8))
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) :
    Prod.map id project <$>
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build setup mldsa sign keyView failure allocation reserve erased helper writer
          selectedSlot knownKeys placeholder handle application)).run
        (localState,embed (table selectedSlot key knownKeys nonces) before) =
      (native setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve mldsa handle application).run
        (project (localState,embed (table selectedSlot key knownKeys nonces) before)) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerProgram.build_source setup codec route wire sign seed scalar candidate provider key
    keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder converted length nonces handle application localState.1.1.server
      (((localState.1.1.environment.receipts,localState.1.2),localState.2)) before
  have observed := congrArg (Functor.map (install localState.1.1)) actual
  simpa only [native, install, evaluate, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native, StateT.run, map_apply, simulateQ_map,
    Functor.map_map, project, RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.project, Prod.map, id_eq] using observed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.source
