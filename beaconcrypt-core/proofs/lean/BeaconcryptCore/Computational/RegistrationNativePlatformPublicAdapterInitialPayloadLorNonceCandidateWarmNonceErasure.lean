-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness
/-! Passive analysis logs, nonce flags, trackers and trusted markers erase while retaining the actual callback block metadata and every operational source result. The literal raw source closure then yields the existing warm actual block execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure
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

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish (project cleanLocal)

variable (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (placeholder : ratchet.RatchetMaterial)

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl Traces)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (Event frontEvent isBuild)
private abbrev Block (n : Nat) := RegistrationNativeRawAdapter.TypedSpec.Domain × List (Event n)
local notation "controller" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign
  selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
local notation "actual" => RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key





open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger (trackedLogged)
variable (nonces : Slot n → CtxNonce)
local notation "closure" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler
  setup codec route wire sign seed scalar candidate provider nonces
local notation "compiled" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.compiled (n := n)
  setup wire sign scalar checks mldsa selectedOwner selectedAccept keyView failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
local notation "witness" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.run
  setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces
local notation "unfiltered" => RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
  RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key

noncomputable def traceFree (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) :=
  (simulateQ unfiltered
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler closure) (compiled work frontBefore)).run (closeBefore,tracker))).run state

/-- Drop only the global event log, retaining actual callback blocks, the actual tracker, the complete source state and the genuine nonce receipt. -/
theorem trace_erases (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) :
    (fun result => ((result.1.1,(result.1.2.1.1,result.1.2.2)),result.2)) <$>
      witness work frontBefore closeBefore tracker state =
    traceFree setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state := by
  have erasedLog := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.tracked_erases
    closure (compiled work frontBefore) closeBefore [] tracker
  have sourceRun := congrArg (fun tree => (simulateQ unfiltered tree).run state) erasedLog
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.run,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.logged, traceFree,
    simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using sourceRun
local notation "component" => RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
  RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key
noncomputable def componentRun (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :=
  (simulateQ component
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler closure) (compiled work frontBefore)).run (closeBefore,tracker))).run state

/-- Erasing only the passive genuine-event flag preserves actual callback blocks and every component/closure/tracker outcome. -/
theorem flag_erases (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) :
    Prod.map id Prod.fst <$>
      traceFree setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state =
    componentRun setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state.1 :=
  RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered_program
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key _ state

noncomputable def trackerFree (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :=
  (simulateQ component
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.untracked closure) (compiled work frontBefore)).run closeBefore)).run state

/-- Removing the passive tracker keeps all actual callback blocks, the complete closure and the original selected component state. -/
theorem tracker_erases (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1,result.1.2.1),result.2)) <$>
      componentRun setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state =
    trackerFree setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore state := by
  have tracked := RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.program_erases closure (compiled work frontBefore) (closeBefore,tracker)
  have sourceRun := congrArg (fun tree => (simulateQ component tree).run state) tracked
  simpa only [componentRun, trackerFree, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using sourceRun

local notation "front" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.frontendBlocks (n := n)
  setup wire sign checks mldsa selectedOwner selectedAccept (setup.dh.publicKey scalar) keyView failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
omit primitive in
private theorem untracked_source : RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.untracked closure =
    closure ∘ₛ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forget := by
  funext query
  cases query <;> simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.untracked,
    QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forget,
    simulateQ_spec_query, simulateQ_pure]

noncomputable def rawRun (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :=
  (simulateQ component
    ((simulateQ closure ((simulateQ front (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)).run (frontBefore,[]))).run closeBefore)).run state

/-- Erasing trusted markers changes no actual callback block, raw typed continuation, closure result or selected component field. -/
theorem markers_erases (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    trackerFree setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore state =
    rawRun setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore state := by
  unfold trackerFree rawRun
  rw [untracked_source, QueryImpl.simulateQ_compose]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.compiled
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.compile_source]

local notation "materials" => table selectedSlot key knownKeys nonces
/-- The literal nested raw source closure is exactly the executable warm block program at the constructed eager table, preserving all callback metadata and full source state. -/
theorem warm_source (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (state : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (result.1.1.1,((result.1.1.2.1,embed materials (result.1.2,result.2)),result.1.1.2.2))) <$>
      rawRun setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore state =
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked
      setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept (setup.dh.publicKey scalar) keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)).run
        ((frontBefore,embed materials (closeBefore,state)),[]) := by
  have sourceRun := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.literal_source
    setup codec route wire sign seed scalar candidate provider materials key
    ((simulateQ front (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)).run (frontBefore,[])) (closeBefore,state)
  have mapped := congrArg (Functor.map (fun result => (result.1.1,((result.1.2.1,result.2),result.1.2.2)))) sourceRun
  have blocks := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.program_source
    setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept (setup.dh.publicKey scalar) keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work) frontBefore [] (embed materials (closeBefore,state))
  simp only [Functor.map_map, RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateFrontendBlockTree.project] at mapped blocks
  simpa only [rawRun, RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal.table] using mapped.trans blocks

/-- Actual nonce-witness metadata reaches the same warm actual block execution after erasing only passive monitors; the complete operational source image is constructed internally. -/
theorem source (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) :
    (fun result => (result.1.1.1,((result.1.1.2.1,embed materials (result.1.2.1.1,result.2.1)),result.1.1.2.2))) <$>
      witness work frontBefore closeBefore tracker state =
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked
      setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept (setup.dh.publicKey scalar) keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)).run
        ((frontBefore,embed materials (closeBefore,state.1)),[]) := by
  have droppedLog := trace_erases setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state
  have droppedFlag := (congrArg (Functor.map (Prod.map id Prod.fst)) droppedLog).trans
    (flag_erases setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state)
  have droppedTracker := (congrArg (Functor.map (fun result => ((result.1.1,result.1.2.1),result.2))) droppedFlag).trans
    (tracker_erases setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state.1)
  have droppedMarkers := droppedTracker.trans
    (markers_erases setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore state.1)
  have warm := congrArg (Functor.map (fun result =>
    (result.1.1.1,((result.1.1.2.1,embed materials (result.1.2,result.2)),result.1.1.2.2)))) droppedMarkers
  simpa only [Functor.map_map,Prod.map_def,id_eq] using warm.trans
    (warm_source setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore state.1)

local notation "baseFront" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n)
  setup checks wire mldsa sign selectedOwner selectedAccept (setup.dh.publicKey scalar) keyView failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
noncomputable def originalRun (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) :=
  (simulateQ unfiltered
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler closure)
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile baseFront work frontBefore)).run (closeBefore,tracker))).run state

/-- Removing only callback metadata preserves the exact original marked client, full source/tracker state and its genuine nonce-event flag. -/
theorem metadata_erases (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) :
    (fun result => (((result.1.1.1,result.1.1.2.1),result.1.2),result.2)) <$>
      traceFree setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state =
    originalRun setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state := by
  have erasedTree := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateMarkedBlockTree.program_erases (n := n)
    setup wire sign checks mldsa selectedOwner selectedAccept (setup.dh.publicKey scalar) keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder work (frontBefore,[])
  have sourceRun := congrArg (fun tree => (simulateQ unfiltered
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler closure) tree).run (closeBefore,tracker))).run state) erasedTree
  simpa only [traceFree, originalRun, RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceWitness.compiled,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile,
    simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using sourceRun

/-- The actual unfiltered client and the actual nonce-witness program have identical complete operational outputs and genuine nonce flag after removing only analysis logs. -/
theorem original_source (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (tracker : Tracker n)
    (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) :
    (fun result => (((result.1.1.1,result.1.1.2.1),(result.1.2.1.1,result.1.2.2)),result.2)) <$>
      witness work frontBefore closeBefore tracker state =
    originalRun setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state := by
  have erasedLog := trace_erases setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state
  have erasedMeta := congrArg (Functor.map (fun result => (((result.1.1.1,result.1.1.2.1),result.1.2),result.2))) erasedLog
  simpa only [Functor.map_map] using erasedMeta.trans
    (metadata_erases setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces work frontBefore closeBefore tracker state)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.traceFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.traceFree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.trace_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.trace_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.componentRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.componentRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.flag_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.flag_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.trackerFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.trackerFree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.tracker_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.tracker_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.rawRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.rawRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.markers_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.markers_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.warm_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.warm_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.originalRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.originalRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.metadata_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.metadata_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.original_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.original_source
