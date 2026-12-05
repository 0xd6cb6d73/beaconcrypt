-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace

/-! The full demand/seal observer on the actual unfiltered Build projects to the checked SDK demand observer. It retains the actual one-seal and hidden-demand source facts on every supported path, along with the complete reached runtime state and all failures. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver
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
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (Event frontEvent)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace (project)

local notation "frontBuild" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build (n := n)
  setup mldsa sign keyView failure allocation reserve erased helper writer selectedSlot knownKeys placeholder
local notation "stageNative" => RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native (n := n)
  setup.source keyView failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder (mldsa := mldsa)

private theorem frontend_source (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.project <$>
      (simulateQ (traceImpl (frontEvent (n := n) (KemSK := KemSK))) ((frontBuild handle application).run before)).run [] =
    simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server
      ((simulateQ (traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace.stageDemand (n := n)))
        ((stageNative handle application).run before)).run []) := by
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.server_project
    ((stageNative handle application).run before)

noncomputable def observed (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) :=
  (fun result => ((result.1.1.1, result.1.2), (result.1.1.2, result.2))) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
      ((simulateQ (traceImpl (frontEvent (n := n) (KemSK := KemSK))) ((frontBuild handle application).run before.1)).run [])).run before.2

omit primitive in
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := bind_pure_comp _ _

private theorem stage_observer (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) :
    (fun result => ((result.1.1.1, result.1.2), (result.1.1.2, result.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.stageDictionary setup codec route wire sign seed scalar candidate provider key)
        ((simulateQ (traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace.stageDemand (n := n)))
          ((stageNative handle application).run before.1)).run [])).run before.2 =
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.maskedBuild setup codec route wire sign seed scalar candidate provider key
      keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa handle application before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native
    RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.build
  simp only [StateT.run,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.maskedBuild,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.maskedObserved,
    map_apply, simulateQ_map, Functor.map_map,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.install]
  rfl

/-- The full demand/seal observer on the actual masked Build has exactly the same demand messages as the checked SDK observer, with complete reached state. -/
theorem demand_source (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) :
    Prod.map (Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.project) id <$>
      observed setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa
        handle application before =
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.maskedBuild setup codec route wire sign seed scalar candidate provider key
      keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa handle application before := by
  have closed := congrArg (fun tree =>
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key) tree).run before.2)
    (frontend_source setup sign keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa handle application before.1)
  rw [← QueryImpl.simulateQ_compose] at closed
  have projected := congrArg (Functor.map (fun result => ((result.1.1.1, result.1.2), (result.1.1.2, result.2)))) closed
  have actual := stage_observer setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa handle application before
  simpa only [observed, simulateQ_map, StateT.run_map, Functor.map_map,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.stageDictionary, Prod.map_def, id_eq] using projected.trans actual

/-- Forgetting only full observer metadata gives the literal actual unfiltered masked callback and all reached state. -/
theorem erases (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) :
    Prod.map Prod.fst id <$>
      observed setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa
        handle application before =
    (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
      (frontBuild handle application)).run before := by
  have projected := congrArg (Functor.map (Prod.map Prod.fst id))
    (demand_source setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa handle application before)
  simpa only [Functor.map_map, Prod.map_def, id_eq] using projected.trans
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.masked_erases setup codec route wire sign seed scalar candidate provider key
      keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa handle application before)

/-- The projected full nonce observer reaches the actual native SDK demand log and complete source-state projection under only the existing source premises. -/
theorem source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) (handle : Nat) (application : Option (Slice U8))
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) :
    Prod.map (Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.project)
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.project <$>
      observed setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa
        handle application (localState, embed (table selectedSlot key knownKeys nonces) before) =
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.nativeBuild setup codec route wire sign seed scalar candidate provider
      keyView failure allocation erased helper writer reserve mldsa handle application
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.project (localState, embed (table selectedSlot key knownKeys nonces) before)) := by
  have projected := congrArg (Functor.map (Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.project))
    (demand_source setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa
      handle application (localState, embed (table selectedSlot key knownKeys nonces) before))
  simpa only [Functor.map_map, Prod.map_def, id_eq] using projected.trans
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.build_source setup codec route wire sign seed scalar candidate provider key
      keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa converted length nonces handle application localState before)

/-- Every actual logged Build path retains the original one-seal allowance and hidden-demand-before-seal source fact. -/
theorem block_good (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState)
    (result : (RustM (Option (U64 × Pqxdh.Bytes)) × List (Event n)) ×
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState))
    (supported : result ∈ support
      (observed setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder mldsa
        handle application before)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.Good selectedSlot none result.1.2 ∧
      result.1.2.countP Event.isSeal ≤ 1 := by
  unfold observed at supported
  rw [support_map] at supported
  obtain ⟨raw, possible, rfl⟩ := supported
  have traced : raw.1 ∈ RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.Traces frontEvent
      ((frontBuild handle application).run before.1) := by
    apply OracleComp.support_simulateQ_run'_subset
      (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key) _ before.2
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst possible
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.build_block keyView failure allocation erased helper sign writer selectedSlot knownKeys placeholder setup mldsa reserve handle application before.1 raw.1 traced

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver.observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver.observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver.demand_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver.demand_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver.erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver.erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver.block_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver.block_good
