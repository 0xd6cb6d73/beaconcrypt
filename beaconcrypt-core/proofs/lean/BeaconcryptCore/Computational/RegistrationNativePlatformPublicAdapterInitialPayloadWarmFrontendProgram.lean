-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameHandler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSourceImage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource

/-! All literal frontend callbacks share one native source dictionary, including the full corrected Finish. Their returned local state uses an explicit projection of the fine record-request journal. The input state is literal; the separately proved journal frame is needed to compose adaptive calls on projected local states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram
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

omit primitive in
private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- Every actual frontend callback preserves an internally constructed same-run source embedding, including terminal source failures and private nonce stops. -/
theorem query_image (nonces : Slot n → CtxNonce) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query ×
      RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.ActualState n KemSK ProviderState P mldsa)
    (supported : result ∈ support ((evaluate
      (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query)).run
        (localState,embed (table selectedSlot key knownKeys nonces) before))) :
    ∃ after : State n KemSK ProviderState, result.2.2 = embed (table selectedSlot key knownKeys nonces) after := by
  simp only [evaluate, StateT.run, support_map] at supported
  obtain ⟨raw, rawSupported, same⟩ := supported
  obtain ⟨represented, _, representedEq⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSourceImage.program
    setup codec route wire sign seed scalar candidate provider (table selectedSlot key knownKeys nonces) key
    ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
      keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run localState)
    before raw rawSupported
  refine ⟨represented.2, ?_⟩
  rw [← same, representedEq]

/-- The actual callback starts from its literal source local state; the internally proved write-only journal frame supplies the projected native input. -/
theorem query_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) (before : State n KemSK ProviderState) :
    Prod.map id project <$>
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
          keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query)).run
        (localState,embed (table selectedSlot key knownKeys nonces) before) =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider key
        checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run
        (project (localState,embed (table selectedSlot key knownKeys nonces) before)) := by
  have frame := RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameHandler.query_source (n := n) setup checks wire sign selectedOwner selectedAccept publicPrekey
    keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query localState
  have ran := congrArg (fun work => (simulateQ
    (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key) work).run
      (embed (table selectedSlot key knownKeys nonces) before)) frame
  have observed := congrArg (Functor.map (fun result => (result.1.1,(result.1.2,view result.2)))) ran
  have cleans : Prod.map id project <$>
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
          keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query)).run
        (localState,embed (table selectedSlot key knownKeys nonces) before) =
    Prod.map id project <$>
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
          keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query)).run
        (cleanLocal localState,embed (table selectedSlot key knownKeys nonces) before) := by
    simp only [simulateQ_map, map_apply, Functor.map_map, evaluate, StateT.run,
      project, RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.initialProject,
      RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.project,
      RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFrontend.publicProject,
      cleanLocal, RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.erase,
      RegistrationBeaconReferenceNativeRecord.erase, Prod.map, id_eq] at observed ⊢
    convert observed using 1
  exact cleans.trans (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.query_source_raw setup codec route wire sign seed scalar candidate provider key
    checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    selectedSlot knownKeys placeholder converted length nonces query (cleanLocal localState) before)

private theorem program_of_step
    (nonces : Slot n → CtxNonce)
    (step : ∀ (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
      (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) (before : State n KemSK ProviderState),
      Prod.map id project <$>
        (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
          (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
            keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query)).run
          (localState,embed (table selectedSlot key knownKeys nonces) before) =
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider key
          checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run
          (project (localState,embed (table selectedSlot key knownKeys nonces) before)))
    {X : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec X)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) (before : State n KemSK ProviderState) :
    Prod.map id project <$>
      (simulateQ (fun query => evaluate
        (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
          keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query)) work).run
          (localState,embed (table selectedSlot key knownKeys nonces) before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider key
        checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run
          (project (localState,embed (table selectedSlot key knownKeys nonces) before)) := by
  induction work using OracleComp.inductionOn generalizing localState before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map, id_eq]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [← step query localState before, bind_map_left]
    apply OracleComp.bind_congr_of_forall_mem_support
    rintro ⟨answer, afterLocal, afterSource⟩ reached
    obtain ⟨after, same⟩ := query_image setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey
      keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
      nonces query localState before (answer,afterLocal,afterSource) reached
    dsimp only at same
    subst afterSource
    exact ih answer afterLocal after

/-- All adaptive callbacks use the exact same warm native source, with only named private journals projected. The local source laws and maintained embedding are derived internally on every path. -/
theorem program_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) {X : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec X)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) (before : State n KemSK ProviderState) :
    Prod.map id project <$>
      (simulateQ (fun query => evaluate
        (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
          keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query)) work).run
          (localState,embed (table selectedSlot key knownKeys nonces) before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider key
        checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run
          (project (localState,embed (table selectedSlot key knownKeys nonces) before)) :=
  program_of_step setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey
    keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces
    (query_source setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey
      keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder converted length nonces)
    work localState before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram.query_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram.query_image

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram.program_source
