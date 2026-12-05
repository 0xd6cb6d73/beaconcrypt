-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog
import BeaconcryptCore.Computational.RegistrationNativePlatformG3RepeatRun
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin
/-! The actual tracked callback-block dictionary is the fully closed native metadata AST, with the literal selective backend and guarded World. The real external-coin embedding is preserved and all source states are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateTrackedNativeSource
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

local notation "nativeBlocks" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks (n := n)
  setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential)
  selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
local notation "nativeBackend" => RegistrationNativeSelectiveHiddenInterpreter.handler
  setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider
local notation "trackedBlocks" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.trackedBlocks
  setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer

/-- Each actual tracked callback has exactly the closed native callback-block source, including every source state and World field. -/
theorem query_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : TState n KemSK ProviderState Platform source × List NativeBlock) :
    (trackedBlocks query).run before =
      (fun result => (result.1.1.1, (((result.1.1.2.1,result.1.2),result.2),result.1.1.2.2))) <$>
        (simulateQ world ((simulateQ nativeBackend ((nativeBlocks query).run (before.1.1.1,before.2))).run before.1.1.2)).run before.1.2 := by
  have nativeRun := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks.query_source (n := n)
    setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential)
    selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    query (before.1.1.1,before.2)
  have closed := congrArg (fun tree =>
    (simulateQ world ((simulateQ nativeBackend tree).run before.1.1.2)).run before.1.2) nativeRun
  simp only [← QueryImpl.simulateQ_compose, RegistrationNativePlatformG3RepeatRun.backend] at closed
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.trackedBlocks, StateT.run] using
    congrArg (Functor.map (fun result => (result.1.1.1, (((result.1.1.2.1,result.1.2),result.2),result.1.1.2.2)))) closed
/-- Every adaptive actual tracked native callback-block run is exactly the fully closed native metadata AST, retaining all source states and the complete guarded World. -/
theorem program_source {A : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : TState n KemSK ProviderState Platform source × List NativeBlock) :
    (simulateQ trackedBlocks work).run before =
      (fun result => (result.1.1.1, (((result.1.1.2.1,result.1.2),result.2),result.1.1.2.2))) <$>
        (simulateQ world ((simulateQ nativeBackend ((simulateQ nativeBlocks work).run (before.1.1.1,before.2))).run before.1.1.2)).run before.1.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rw [query_source setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer query before]
      simp only [bind_map_left, map_bind]
      exact bind_congr fun result => ih result.1.1.1 (((result.1.1.2.1,result.1.2),result.2),result.1.1.2.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateTrackedNativeSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateTrackedNativeSource.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateTrackedNativeSource.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateTrackedNativeSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateTrackedNativeSource.program_source
