-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameHandler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSourceImage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource

/-! The marked source program has the same complete native frontend observation after explicitly erasing its private slot tracker. This keeps every result, monitor, legacy-parser value and protocol state carried in the continuation. It does not claim a joint native selected-slot correspondence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMarkedSource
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

local notation "front" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
  keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
local notation "actual" => RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual (n := n) setup codec route wire sign seed scalar candidate provider key

omit primitive in
private theorem untracked_eq :
    RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.untracked actual =
      QueryImpl.compose actual RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forget := by
  funext query
  cases query with
  | inl query => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.untracked,
      QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forget, simulateQ_spec_query]
  | inr active => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.untracked,
      QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forget, simulateQ_pure]

private theorem evaluate_program {X : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec X) :
    evaluate actual (simulateQ front work) = simulateQ (fun query => evaluate actual (front query)) work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate_hom _).map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query,
      (RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate_hom _).map_bind, ih]

private theorem erase_source {X : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed X)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : Source n KemSK ProviderState) (tracker : RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Tracker n) :
    Prod.map id Prod.fst <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile front work localState)).run (before,tracker) =
      (simulateQ actual ((simulateQ front (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)).run localState)).run before := by
  have forgotten := RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.program_erases actual
    (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile front work localState) (before,tracker)
  rw [untracked_eq setup codec route wire sign seed scalar candidate provider key,
    QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile_erases] at forgotten
  exact forgotten

/-- Every marked adaptive frontend program retains the exact native source observation after erasing only its private tracker and the named source journals. -/
theorem program_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) {X : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed X)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) (before : State n KemSK ProviderState)
    (tracker : RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Tracker n) :
    (fun result => (result.1.1,project (result.1.2,result.2.1))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile front work localState)).run
          (embed (table selectedSlot key knownKeys nonces) before,tracker) =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider key
        checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)).run
          (project (localState,embed (table selectedSlot key knownKeys nonces) before)) := by
  have forgotten := erase_source setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey
    keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
    work localState (embed (table selectedSlot key knownKeys nonces) before) tracker
  have observed := congrArg (Functor.map (fun result => (result.1.1,project (result.1.2,result.2)))) forgotten
  have native := RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram.program_source setup codec route wire sign seed scalar candidate provider key
    checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    selectedSlot knownKeys placeholder converted length nonces
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work) localState before
  rw [← evaluate_program setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey
    keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder] at native
  simp only [evaluate, StateT.run, Functor.map_map, Prod.map, id_eq] at observed native ⊢
  exact observed.trans native

/-- The complete actual initial-payload client has this same native source observation, with the original parser/ledger and private application result retained. The fixed challenge bit adds no source draw. -/
theorem initial_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    {X : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec X)
    (monitor : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) (before : State n KemSK ProviderState)
    (tracker : RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Tracker n) :
    (fun result => (result.1.1,project (result.1.2,result.2.1))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile front
          (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile setup.source.crypto wire serverKeyId bounds
            (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work monitor)) localState)).run
          (embed (table selectedSlot key knownKeys nonces) before,tracker) =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider key
        checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
        (RegistrationNativeFullCompiler.compile setup.source.crypto wire serverKeyId bounds .P
          (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor))).run
          (project (localState,embed (table selectedSlot key knownKeys nonces) before)) := by
  have complete := program_source setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey
    keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder converted length nonces
    (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile setup.source.crypto wire serverKeyId bounds
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work monitor)) localState before tracker
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.initial_source] at complete
  exact complete

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMarkedSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMarkedSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMarkedSource.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMarkedSource.initial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmMarkedSource.initial_source
