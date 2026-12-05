-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameHandler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSourceImage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource

/-! The actual typed masked block logger transports its Server Build demand sequence to the concrete warm native SDK observer. The maintained eager source image, all failure paths and the write-only record journal quotient are derived internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource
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

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (Event isBuild)
open RegistrationNativeRelatedFamily (Message)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences (serverDemands)
private abbrev Block (n : Nat) := RegistrationNativeRawAdapter.TypedSpec.Domain × List (Event n)
local notation "observedBuild" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.nativeBuild
  setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reservePeer mldsa

def logProject (before : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P × Source n KemSK ProviderState) × List (Block n)) :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.project before.1, serverDemands before.2)

noncomputable def native : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa × List Message) ProbComp)
  | .inr (.build handle application) => fun before =>
      (fun result => (result.1.1, ((cleanLocal result.2.1,result.2.2),before.2 ++ result.1.2))) <$>
        observedBuild handle application before.1
  | query => fun before =>
      (fun result => (result.1,(result.2,before.2))) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider key checks mldsa
          selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1

private theorem build_clean (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa) :
    observedBuild handle application (cleanLocal before.1,before.2) = observedBuild handle application before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.nativeBuild
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.install
    cleanLocal RegistrationBeaconReferenceNativeRecord.erase
  rfl
omit primitive in
private theorem append_log (log : List (Block n)) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (events : List (Event n)) :
    serverDemands (log ++ [(query,events)]) = serverDemands log ++
      (if isBuild query then RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.project events else []) := by
  rcases query with coin | command
  · simp only [serverDemands, List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, isBuild, Bool.false_eq_true, ite_false]
  · cases command <;> simp only [serverDemands, List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, isBuild, Bool.false_eq_true, ite_false, ite_true]

private theorem build_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) (handle : Nat) (application : Option (Slice U8))
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (log : List (Block n)) :
    Prod.map id (logProject mldsa) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked
        setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder (.inr (.build handle application))).run
        ((localState,embed (table selectedSlot key knownKeys nonces) before),log) =
    (native setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.build handle application))).run
        (logProject mldsa ((localState,embed (table selectedSlot key knownKeys nonces) before),log)) := by
  have source := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver.source
    setup codec route wire sign seed scalar candidate provider key keyView failure allocation erased helper writer reservePeer selectedSlot knownKeys placeholder mldsa
    converted length nonces handle application localState before
  have updated := congrArg (Functor.map (fun result =>
    (result.1.1, ((cleanLocal result.2.1,result.2.2),serverDemands log ++ result.1.2)))) source
  simp only [native, StateT.run, logProject, RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.project]
  rw [build_clean (before := (localState, view (embed (table selectedSlot key knownKeys nonces) before)))]
  unfold logProject
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildObserver.observed,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.project,
    RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.project,
    StateT.run, Functor.map_map, append_log, isBuild, ite_true, Prod.map_def, id_eq,
    OracleSpec.Range, RegistrationNativeRawAdapter.TypedSpec, OracleSpec.add_apply_inr, RegistrationNativeRawAdapter.CommandSpec] using updated

private theorem native_other (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (ordinary : isBuild query = false)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa × List Message) :
    (native setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
    (fun result => (result.1,(result.2,before.2))) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider key checks mldsa
        selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1 := by
  rcases query with coin | command
  · rfl
  · cases command <;> first | rfl | simp only [isBuild, Bool.true_eq_false] at ordinary

private theorem nonbuild_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (ordinary : isBuild query = false)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (log : List (Block n)) :
    Prod.map id (logProject mldsa) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked
        setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run
        ((localState,embed (table selectedSlot key knownKeys nonces) before),log) =
    (native setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query).run
        (logProject mldsa ((localState,embed (table selectedSlot key knownKeys nonces) before),log)) := by
  have erasedRun := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.query_erases
    setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query
      ((localState,embed (table selectedSlot key knownKeys nonces) before),log)
  have projected := congrArg (Functor.map (fun result =>
    (result.1,(RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.project result.2,serverDemands log)))) erasedRun
  have source := RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendProgram.query_source
    setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder converted length nonces query localState before
  have mapped := congrArg (Functor.map (fun result => (result.1,(result.2,serverDemands log)))) source
  simp only [Functor.map_map, Prod.map_def, id_eq] at projected mapped
  rw [native_other (query := query) (ordinary := ordinary)]
  have complete := projected.trans mapped
  unfold logProject
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked,
    StateT.run, Functor.map_map, append_log, ordinary, Bool.false_eq_true, ite_false, List.append_nil, Prod.map_def, id_eq] using complete

/-- Every actual typed callback transports its Server demand observation and complete source projection to the concrete native Build-log dictionary. -/
theorem query_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (log : List (Block n)) :
    Prod.map id (logProject mldsa) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked
        setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run
        ((localState,embed (table selectedSlot key knownKeys nonces) before),log) =
    (native setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query).run
        (logProject mldsa ((localState,embed (table selectedSlot key knownKeys nonces) before),log)) := by
  rcases query with coin | command
  · exact nonbuild_source setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder converted length nonces (.inl coin) rfl localState before log
  · cases command with
    | build handle application =>
      exact build_source setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder converted length nonces handle application localState before log
    | _ =>
      exact nonbuild_source setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder converted length nonces _ rfl localState before log

/-- The entire adaptive actual typed frontend retains its Server demand sequence and full source projection, deriving the eager-image invariant internally. -/
theorem program_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) (log : List (Block n)) :
    Prod.map id (logProject mldsa) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked
        setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work).run
        ((localState,embed (table selectedSlot key knownKeys nonces) before),log) =
    (simulateQ (native setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer) work).run
        (logProject mldsa ((localState,embed (table selectedSlot key knownKeys nonces) before),log)) := by
  induction work using OracleComp.inductionOn generalizing localState before log with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map_apply, id_eq]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [← query_source setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder converted length nonces query localState before log,
      bind_map_left]
    apply OracleComp.bind_congr_of_forall_mem_support
    rintro ⟨answer,⟨afterLocal,afterSource⟩,afterLog⟩ reached
    obtain ⟨after,same⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.query_image
      setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder nonces query localState before log
        (answer,(afterLocal,afterSource),afterLog) reached
    dsimp only at same
    subst afterSource
    exact ih answer afterLocal after afterLog

/-- Erasing the native Server demand log restores the existing warm native callback, retaining all reached source state. -/
theorem query_erases (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa × List Message) :
    Prod.map id Prod.fst <$>
      (native setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
    (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider key checks mldsa
      selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1 := by
  rcases query with coin | command
  · simp only [native, StateT.run, Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta, id_map']
  · cases command with
    | build handle application =>
      have erasedRun := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.native_erases
        setup codec route wire sign seed scalar candidate provider keyView failure allocation erased helper writer reservePeer mldsa handle application before.1
      have cleaned := congrArg (Functor.map (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.cleanResult mldsa)) erasedRun
      unfold native RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native
      unfold RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.cleanResult at cleaned ⊢
      simpa only [StateT.run, Functor.map_map, Prod.map_def, id_eq,
        OracleSpec.Range, RegistrationNativeRawAdapter.TypedSpec, OracleSpec.add_apply_inr, RegistrationNativeRawAdapter.CommandSpec] using cleaned
    | _ => simp only [native, StateT.run, Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta, id_map']

/-- Dropping only Server demand metadata recovers the complete existing adaptive warm native execution, with all results and state preserved. -/
theorem program_erases (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa × List Message) :
    Prod.map id Prod.fst <$>
      (simulateQ (native setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer) work).run before =
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native setup codec route wire sign seed scalar candidate provider key checks mldsa
      selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run before.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_erases setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.logProject' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.logProject

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.query_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.query_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.program_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.program_erases
