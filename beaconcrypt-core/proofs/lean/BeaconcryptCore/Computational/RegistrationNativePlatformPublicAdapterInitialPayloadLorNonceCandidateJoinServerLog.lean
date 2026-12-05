-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin
/-! Actual typed native callback demand blocks under the selective backend and full guarded World transport to the warm native Server log. Original source state, public coin provenance and failures are retained; the join only projects the previously named analysis journals and counters. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState (TState CState proj pi)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther (tracked native tracked_unfold tracked_program)

private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

variable {n : Nat} {ι KemSK : Type} {base : OracleSpec ι}
variable {ProviderState Platform E : Type} [primitive : AdapterSealPrimitive.Operations]

variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (credential : RegistrationNativeMldsa.Credential source)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)
    (key : CtxRomAuth.CtxKey) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))


open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks (NativeBlock)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure (serverLog)
local notation "rawBlocks" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.platformBlocks (n := n)
  setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential)
  selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
local notation "backend" => RegistrationNativePlatformSelectiveEntropyBackend.handler
  setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider
local notation "world" => CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route

noncomputable def trackedBlocks : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (TState n KemSK ProviderState Platform source × List NativeBlock) ProbComp) := fun query before =>
  (fun result => (result.1.1.1, (((result.1.1.2.1,result.1.2),result.2),result.1.1.2.2))) <$>
    (simulateQ world ((simulateQ backend ((rawBlocks query).run (before.1.1.1,before.2))).run before.1.1.2)).run before.1.2

def logProject {source : RegistrationNativeMldsa.Source} (stop : Bool)
    (before : TState n KemSK ProviderState Platform source × List NativeBlock) :=
  (pi stop before.1,serverLog before.2)

/-- Erasing only the actual callback block metadata recovers the existing tracked callback and its entire backend/World state. -/
theorem query_erases (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : TState n KemSK ProviderState Platform source × List NativeBlock) :
    Prod.map id Prod.fst <$>
      (trackedBlocks setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.tracked setup checks wire route source credential seed scalar candidate provider
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1 := by
  have erasedRaw := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.query_erases (n := n)
    setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential)
    selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query (before.1.1.1,before.2)
  have closed := congrArg (fun tree => (simulateQ world ((simulateQ backend tree).run before.1.1.2)).run before.1.2) erasedRaw
  have mapped := congrArg (Functor.map (fun result => (result.1.1.1,((result.1.1.2,result.1.2),result.2)))) closed
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.tracked_unfold]
  simpa only [trackedBlocks, StateT.run, simulateQ_map, map_apply, Functor.map_map, Prod.map_def, id_eq] using mapped
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (traceImpl)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativePlatformTrace (platformDemand)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish (cleanLocal)
omit primitive in
private theorem server_append (log : List NativeBlock) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (messages : List RegistrationNativeRelatedFamily.Message) :
    serverLog (log ++ [(query,messages)]) = serverLog log ++ (match query with | .inr (.build _ _) => messages | _ => []) := by
  simp only [serverLog, List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

include key in
private theorem build_projected (handle : Nat) (application : Option (Slice U8))
    (stop : Bool) (before : TState n KemSK ProviderState Platform source × List NativeBlock) :
    Prod.map id (logProject stop) <$>
      (trackedBlocks setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.build handle application))).run before =
    (fun result => (result.1.1, ((cleanLocal result.2.1,result.2.2),serverLog before.2 ++ result.1.2))) <$>
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource.observed
        setup route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential)
        seed scalar candidate provider view failure allocation erased helper writer reservePeer source wire handle application
          ((before.1.1.1,stop),(before.1.1.2,proj before.1.2)) := by
  have sourceRun := RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.tracked_program setup wire route seed scalar candidate provider
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) key
    ((simulateQ (traceImpl (platformDemand (n := n) (KemSK := KemSK)))
      ((RegistrationNativePlatformPublicFrontend.handler setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source
        (RegistrationNativeMldsa.owned source credential) selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.build handle application))).run before.1.1.1)).run []) before.1.1.2 before.1.2
  have mapped := congrArg (Functor.map (fun result =>
    (result.1.1.1, ((cleanLocal (result.1.1.2,stop),result.2),serverLog before.2 ++ result.1.2)))) sourceRun
  unfold logProject
  simpa only [trackedBlocks, RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.platformBlocks,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource.observed,
    RegistrationNativePlatformPublicFrontend.handler, pi, StateT.run, simulateQ_map, map_apply, Functor.map_map,
    server_append, Prod.map_def, id_eq, OracleSpec.Range, RegistrationNativeRawAdapter.TypedSpec,
    OracleSpec.add_apply_inr, RegistrationNativeRawAdapter.CommandSpec] using mapped

local notation "observedBuild" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.nativeBuild
  setup (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
  (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider view failure allocation erased helper writer reservePeer source
local notation "warm" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.native
  setup (RegistrationNativeWire.ledgerCodec wire) route (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
  (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider key checks source selectedOwner selectedAccept (setup.dh.publicKey scalar)
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

private theorem clean_build (handle : Nat) (application : Option (Slice U8))
    (before : CState n KemSK ProviderState Platform source) :
    observedBuild handle application (cleanLocal before.1,before.2) = observedBuild handle application before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.nativeBuild
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBuildTrace.install
    cleanLocal RegistrationBeaconReferenceNativeRecord.erase
  rfl

private theorem build_source (handle : Nat) (application : Option (Slice U8))
    (stop : Bool) (before : TState n KemSK ProviderState Platform source × List NativeBlock) :
    Prod.map id (logProject stop) <$>
      (trackedBlocks setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.build handle application))).run before =
    (warm (.inr (.build handle application))).run (logProject stop before) := by
  rw [build_projected (key := key) (before := before), RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource.source]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.native, StateT.run, logProject, pi]
  rw [clean_build (before := ((before.1.1.1,stop),(before.1.1.2,proj before.1.2)))]

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (isBuild)
omit primitive in
private theorem server_other (log : List NativeBlock) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (ordinary : isBuild query = false) (messages : List RegistrationNativeRelatedFamily.Message) :
    serverLog (log ++ [(query,messages)]) = serverLog log := by
  rcases query with coin | command
  · simp only [server_append, List.append_nil]
  · cases command with
    | build _ _ => simp only [isBuild, Bool.true_eq_false] at ordinary
    | _ => simp only [server_append, List.append_nil]

private theorem warm_other (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (ordinary : isBuild query = false)
    (before : CState n KemSK ProviderState Platform source × List RegistrationNativeRelatedFamily.Message) :
    (warm query).run before =
    (fun result => (result.1,(result.2,before.2))) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.native setup checks wire route source credential seed scalar candidate provider key
        selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1 := by
  rcases query with coin | command
  · rfl
  · cases command <;> first | rfl | simp only [isBuild, Bool.true_eq_false] at ordinary

private theorem nonbuild_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (ordinary : isBuild query = false)
    (stop : Bool) (before : TState n KemSK ProviderState Platform source × List NativeBlock) :
    Prod.map id (logProject stop) <$>
      (trackedBlocks setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
    (warm query).run (logProject stop before) := by
  have erasedRun := query_erases setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer query before
  have projected := congrArg (Functor.map (fun result => (result.1,(pi stop result.2,serverLog before.2)))) erasedRun
  have sourceRun := RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.query_join setup checks wire route source credential seed scalar candidate provider key
    selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query stop before.1
  have mapped := congrArg (Functor.map (fun result => (result.1,(result.2,serverLog before.2)))) sourceRun
  simp only [Functor.map_map, Prod.map_def, id_eq] at projected mapped
  rw [warm_other (query := query) (ordinary := ordinary)]
  have complete := projected.trans mapped
  unfold logProject
  simpa only [trackedBlocks, RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.platformBlocks,
    StateT.run, simulateQ_map, map_apply, Functor.map_map,
    server_other (query := query) (ordinary := ordinary), Prod.map_def, id_eq] using complete

/-- Every actual tracked typed callback retains its Server demand sequence under the original source join to the concrete warm native logger. -/
theorem query_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (stop : Bool) (before : TState n KemSK ProviderState Platform source × List NativeBlock) :
    Prod.map id (logProject stop) <$>
      (trackedBlocks setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query).run before =
    (warm query).run (logProject stop before) := by
  rcases query with coin | command
  · exact nonbuild_source setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer (.inl coin) rfl stop before
  · cases command with
    | build handle application =>
      exact build_source setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer handle application stop before
    | _ =>
      exact nonbuild_source setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer _ rfl stop before

/-- The entire adaptive actual tracked block program and warm native Server logger have the same retained Server demand sequence and source-state projection. -/
theorem program_source {A : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (stop : Bool) (before : TState n KemSK ProviderState Platform source × List NativeBlock) :
    Prod.map id (logProject stop) <$>
      (simulateQ (trackedBlocks setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer) work).run before =
    (simulateQ warm work).run (logProject stop before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ (logProject stop)
    (fun query state => query_source setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query stop state) work before

/-- Metadata erasure of the whole adaptive tracked block program restores the original actual tracked frontend execution and full World. -/
theorem program_erases {A : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : TState n KemSK ProviderState Platform source × List NativeBlock) :
    Prod.map id Prod.fst <$>
      (simulateQ (trackedBlocks setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer) work).run before =
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.tracked setup checks wire route source credential seed scalar candidate provider
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run before.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_erases setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.trackedBlocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.trackedBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.logProject' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.logProject

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.query_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.query_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.program_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.program_erases
