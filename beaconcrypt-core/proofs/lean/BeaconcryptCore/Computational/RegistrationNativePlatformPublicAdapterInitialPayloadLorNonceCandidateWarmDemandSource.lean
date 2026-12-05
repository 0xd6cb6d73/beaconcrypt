-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace

/-! The same actual SDK service-request log carries the material-demand observer through both literal warm dictionaries, preserving all reached source state and optional failures. No caller execution or AD/hash law is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource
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

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog (requestLog)
open RegistrationNativeRelatedFamily (Message)

noncomputable def stageDictionary :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n)
      (StateT (Source n KemSK ProviderState) ProbComp) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key ∘ₛ
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server
local notation "stageCompiler" => RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n)
  setup.source keyView failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder
local notation "warmTarget" => RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.target (n := n)
  setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder

/-- The actual warm SDK dictionary is literally the real closure interpreting the masked five-leaf compiler. -/
theorem stage_dictionary :
    ((stageDictionary setup codec route wire sign seed scalar candidate provider key).mapStateTBase stageCompiler).flattenStateT = warmTarget := by
  funext query before
  rcases before with ⟨current, state⟩
  change (((stageDictionary setup codec route wire sign seed scalar candidate provider key).mapStateTBase stageCompiler).flattenStateT query).run (current, state) =
    (warmTarget query).run (current, state)
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp only [stageDictionary, RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.target,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmServerQueries.controller, evaluate, StateT.run]
  rw [← QueryImpl.simulateQ_compose]

/-- Closing the literal masked SDK compiler is the actual warm SDK dictionary on every adaptive path. -/
theorem stage_program_source {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (current : PublicState P × Bool) (state : Source n KemSK ProviderState) :
    (simulateQ (stageDictionary setup codec route wire sign seed scalar candidate provider key)
      ((simulateQ stageCompiler work).run current)).run state =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ warmTarget work).run (current, state) := by
  have actual := simulateQ_mapStateTBase_run_eq_map_flattenStateT
    (stageDictionary setup codec route wire sign seed scalar candidate provider key) stageCompiler work current state
  rw [stage_dictionary setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder] at actual
  exact actual

noncomputable def maskedObserved {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (before : ActualState n KemSK ProviderState P) :
    ProbComp ((X × List Message) × ActualState n KemSK ProviderState P) :=
  (fun result => ((result.1.1.1, result.1.2), (result.1.1.2, result.2))) <$>
    (simulateQ (stageDictionary setup codec route wire sign seed scalar candidate provider key)
      ((simulateQ (traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace.stageDemand (n := n)))
        ((simulateQ stageCompiler work).run before.1)).run [])).run before.2

/-- Observing the actual masked compiler's material demands gives the literal SDK request log on the same complete runtime state. -/
theorem masked_source {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (before : ActualState n KemSK ProviderState P) :
    maskedObserved setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder work before =
      (simulateQ warmTarget (requestLog work)).run before := by
  unfold maskedObserved
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateServiceTrace.stage_source (n := n)
    setup.source keyView failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder work before.1]
  simp only [simulateQ_map, StateT.run_map]
  rw [stage_program_source setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve
    selectedSlot knownKeys placeholder (requestLog work) before.1 before.2]
  simp only [Functor.map_map, Prod.mk.eta, id_map']

local notation "nativeCompiler" => RegistrationNativePlatformServerFrontendCompiler.target (n := n)
  setup.source keyView failure allocation erased helper sign writer reserve
local notation "nativeDictionary" => RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.dictionary (n := n)
  setup codec route wire sign seed scalar candidate provider
local notation "nativeTarget" => RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.target (n := n)
  setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve

noncomputable def nativeObserved {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (before : NativeState n KemSK ProviderState P) :
    ProbComp ((X × List Message) × NativeState n KemSK ProviderState P) :=
  (fun result => ((result.1.1.1, result.1.2), ((result.1.1.2, before.1.2), result.2))) <$>
    (simulateQ nativeDictionary
      ((simulateQ (traceImpl (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.nativeDemand (n := n)))
        ((simulateQ nativeCompiler work).run before.1.1)).run [])).run before.2

/-- The actual native material-demand observer is the same executable SDK request log, preserving the real runtime frame and stop coordinate. -/
theorem native_source {X : Type} (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (before : NativeState n KemSK ProviderState P) :
    nativeObserved setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve work before =
      (simulateQ nativeTarget (requestLog work)).run before := by
  unfold nativeObserved
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeServiceTrace.native_source (n := n)
    setup.source keyView failure allocation erased helper sign writer reserve work before.1.1]
  simp only [simulateQ_map, StateT.run_map]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.program_source setup codec route wire sign seed scalar candidate provider
    keyView failure allocation erased helper writer reserve (requestLog work) before]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.evaluateNative, StateT.run, Functor.map_map]


/-- The actual masked and native warm executions retain the same complete material-demand sequence and all reached runtime state, without a caller source law. -/
theorem program_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) {X : Type}
    (work : OracleComp RegistrationNativePlatformServerFrontendProgram.Spec X)
    (current : PublicState P × Bool) (before : State n KemSK ProviderState) :
    Prod.map id project <$>
      maskedObserved setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder
        work (current, embed (table selectedSlot key knownKeys nonces) before) =
    nativeObserved setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reserve
      work (project (current, embed (table selectedSlot key knownKeys nonces) before)) := by
  rw [masked_source, native_source]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServiceLog.program_source
    setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reserve selectedSlot knownKeys placeholder
    converted length nonces work current before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.stageDictionary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.stageDictionary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.stage_dictionary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.stage_dictionary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.stage_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.stage_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.maskedObserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.maskedObserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.masked_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.masked_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.nativeObserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.nativeObserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.native_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmDemandSource.program_source
