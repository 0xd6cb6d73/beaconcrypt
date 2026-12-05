-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly
/-! Literal closure of the initial Stage retains the separate private-call bill. All actual backend demand, seed resolution, ordinary record, allocation and other shared public effects remain in the executable controller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds (StagePrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds (ServerPrivate)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce)

/-- Each actual Stage closure leaf consumes exactly its own private-call allowance; World effects consume zero. -/
theorem stage_query (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage query)).run before).IsQueryBoundP IsPrivate
        (if StagePrivate query then 1 else 0) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.query setup codec route wire sign seed scalar candidate provider nonces]
  cases query with
  | inl effect =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.stage,
      StateT.run, isQueryBoundP_map_iff, StagePrivate, ite_false] using
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.effects_bound effect before.2
  | inr query =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.stage,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.ctx, StateT.run,
      StagePrivate, isQueryBoundP_query_bind_iff]
    constructor
    · by_cases hit : IsPrivate query <;> simp only [hit, ite_true, ite_false, not_false_eq_true, true_or, Nat.zero_lt_succ, or_true]
    · intro reply
      exact isQueryBoundP_pure _ _ _

/-- Closing an adaptive Stage continuation preserves its complete private-call bound. -/
theorem stage_program (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (budget : Nat) (bounded : work.IsQueryBoundP StagePrivate budget)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work)).run before).IsQueryBoundP IsPrivate budget := by
  rw [← QueryImpl.simulateQ_compose]
  apply bounded.simulateQ_run_StateT_of_step
  intro query current
  exact stage_query setup codec route wire sign seed scalar candidate provider nonces query current

/-- The actual material-demand callback contributes zero additional private initial calls. -/
theorem server_query (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server query)).run before).IsQueryBoundP IsPrivate
        (if ServerPrivate query then 1 else 0) := by
  cases query with
  | inl message =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler, ServerPrivate, ite_false] using
      RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.backend_bound setup codec route wire sign seed scalar candidate provider nonces (.inr message) before
  | inr query => exact stage_query setup codec route wire sign seed scalar candidate provider nonces query before

/-- The complete actual Server embedding retains the initial-call allowance across every adaptive source leaf. -/
theorem server_program (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) A)
    (budget : Nat) (bounded : work.IsQueryBoundP ServerPrivate budget)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server work)).run before).IsQueryBoundP IsPrivate budget := by
  rw [← QueryImpl.simulateQ_compose]
  apply bounded.simulateQ_run_StateT_of_step
  intro query current
  exact server_query setup codec route wire sign seed scalar candidate provider nonces query current

variable [primitive : AdapterSealPrimitive.Operations]

/-- One literal compiled native Build, including pin, occupancy, reservation, full record/sign/writer and installation, has at most one private initial-key call. -/
theorem build (mldsa : RegistrationNativeMldsa.Source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build setup mldsa sign view failure allocation reservePeer erased helper writer
        selectedSlot knownKeys placeholder handle application).run front)).run before).IsQueryBoundP IsPrivate 1 := by
  exact server_program setup codec route wire sign seed scalar candidate provider nonces _ 1
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.native setup.source view failure allocation erased helper sign writer reservePeer
      selectedSlot knownKeys placeholder handle application front) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds.stage_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds.stage_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds.stage_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds.stage_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds.server_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds.server_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds.server_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds.server_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds.build
