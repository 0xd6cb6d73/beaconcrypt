-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace

/-! The literal public native Build, instrumented before interpretation with its actual demand logger, executes the concrete warm SDK observer. The source relation is derived from the generic existing compiler-source theorem at the instrumented actual tree and preserves complete reached state and failures. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource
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

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace (platformDemand serverEmbedding)
private def localInstall (front : RegistrationNativePlatformPublicFrontend.State mldsa P)
    (result : ServiceResult × PublicState P) : RustM (Option (U64 × Pqxdh.Bytes)) × RegistrationNativePlatformPublicFrontend.State mldsa P :=
  (RegistrationNativePlatformPublicFrontend.responseBytes result.1.1,
    ({ front.1 with server := result.1.2, environment := { front.1.environment with receipts := result.2.1, recordRequests := [] } }, result.2.2))
local notation "nativeCompiler" => RegistrationNativePlatformServerFrontendCompiler.target (n := n)
  setup.source keyView failure allocation erased helper sign writer reserve
local notation "sdk" => RegistrationNativePlatformServerFrontendProgram.program

omit primitive in
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := bind_pure_comp _ _

private theorem build_tree (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicFrontend.State mldsa P) :
    (simulateQ (traceImpl (platformDemand (n := n) (KemSK := KemSK)))
      ((RegistrationNativePlatformPublicFrontend.executeLocal
        (RegistrationNativePlatformPublicFrontend.build setup sign keyView failure allocation erased helper writer reserve handle application mldsa)).run before)).run [] =
    Prod.map (localInstall mldsa before) id <$>
      simulateQ (serverEmbedding (KemSK := KemSK))
        ((simulateQ (traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand (n := n)))
          ((simulateQ nativeCompiler ((sdk handle application).run before.1.server)).run (before.1.environment.receipts,before.2))).run []) := by
  unfold RegistrationNativePlatformPublicFrontend.executeLocal RegistrationNativePlatformPublicFrontend.build
  simp only [StateT.run, simulateQ_map]
  rw [map_apply, ← QueryImpl.simulateQ_compose RegistrationNativePlatformPublicFrontend.embedLocal RegistrationNativePlatformPublicFrontend.buildEmbedding]
  have projected := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace.server_program (KemSK := KemSK)
    ((simulateQ nativeCompiler ((sdk handle application).run before.1.server)).run (before.1.environment.receipts,before.2)) []
  have mapped := congrArg (Functor.map (Prod.map (localInstall mldsa before) id)) projected
  unfold localInstall at mapped ⊢
  simpa only [StateT.run, serverEmbedding] using mapped.symm
variable (ledgerWire : RegistrationNativeWire.Wire)
local notation "nativeActual" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual (n := n)
  setup (RegistrationNativeWire.ledgerCodec ledgerWire) route wire sign seed scalar candidate provider

noncomputable def observed (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa) :=
  (fun result => ((result.1.1.1, result.1.2), ((result.1.1.2, before.1.2), result.2))) <$>
    (simulateQ nativeActual
      ((simulateQ (traceImpl (platformDemand (n := n) (KemSK := KemSK)))
        ((RegistrationNativePlatformPublicFrontend.executeLocal
          (RegistrationNativePlatformPublicFrontend.build setup sign keyView failure allocation erased helper writer reserve handle application mldsa)).run before.1.1)).run [])).run before.2

/-- The demand observer on the literal public native Build executes the actual warm native SDK demand dictionary and installs exactly the same full frontend/runtime state. -/
theorem source (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa) :
    observed setup route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve mldsa ledgerWire handle application before =
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.nativeBuild
      setup (RegistrationNativeWire.ledgerCodec ledgerWire) route wire sign seed scalar candidate provider
      keyView failure allocation erased helper writer reserve mldsa handle application before := by
  unfold observed
  rw [build_tree]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  have joined := RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.server_program
    setup ledgerWire route seed scalar candidate provider wire sign
    ((simulateQ (traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand (n := n)))
      ((simulateQ nativeCompiler ((sdk handle application).run before.1.1.1.server)).run (before.1.1.1.environment.receipts,before.1.1.2))).run []) before.2
  rw [← QueryImpl.simulateQ_compose RegistrationNativePlatformPublicFrontend.embedLocal RegistrationNativePlatformPublicFrontend.buildEmbedding] at joined
  unfold serverEmbedding
  rw [joined]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.nativeBuild
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.nativeObserved
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.install localInstall
  simp only [Functor.map_map]
  rfl

/-- Dropping only demand metadata recovers the existing actual native Build callback with the complete native state. -/
theorem native_erases (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa) :
    Prod.map Prod.fst id <$>
      observed setup route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve mldsa ledgerWire handle application before =
    (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.native
      setup (RegistrationNativeWire.ledgerCodec ledgerWire) route wire sign seed scalar candidate provider
      keyView failure allocation erased helper writer reserve mldsa handle application).run before := by
  rw [source]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.native_erases
    setup (RegistrationNativeWire.ledgerCodec ledgerWire) route wire sign seed scalar candidate provider
    keyView failure allocation erased helper writer reserve mldsa handle application before

omit primitive in
private theorem trace_erases (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) A) (log : List RegistrationNativeRelatedFamily.Message) :
    Prod.fst <$> (simulateQ (traceImpl platformDemand) work).run log = work := by
  induction work using OracleComp.inductionOn generalizing log with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    simp only [traceImpl, StateT.run, map_bind, bind_assoc, pure_bind]
    apply bind_congr
    intro reply
    exact ih reply _

/-- The executable observer has the literal original public native Build source as its metadata erasure, before using the SDK source theorem. -/
theorem callback_erases (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa) :
    Prod.map Prod.fst id <$>
      observed setup route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve mldsa ledgerWire handle application before =
    (fun result => (result.1.1, ((result.1.2, before.1.2), result.2))) <$>
      (simulateQ nativeActual
        ((RegistrationNativePlatformPublicFrontend.executeLocal
          (RegistrationNativePlatformPublicFrontend.build setup sign keyView failure allocation erased helper writer reserve handle application mldsa)).run before.1.1)).run before.2 := by
  have raw := congrArg (fun tree => (simulateQ nativeActual tree).run before.2)
    (trace_erases ((RegistrationNativePlatformPublicFrontend.executeLocal
      (RegistrationNativePlatformPublicFrontend.build setup sign keyView failure allocation erased helper writer reserve handle application mldsa)).run before.1.1) [])
  have mapped := congrArg (Functor.map (fun result => (result.1.1, ((result.1.2, before.1.2), result.2)))) raw
  simpa only [observed, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource.observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource.observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource.native_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource.native_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource.callback_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource.callback_erases
