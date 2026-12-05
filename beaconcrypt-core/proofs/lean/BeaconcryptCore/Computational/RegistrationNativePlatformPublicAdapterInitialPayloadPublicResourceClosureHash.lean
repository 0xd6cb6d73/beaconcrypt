-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly
/-! Closing the actual source Stage into the canonical World preserves its derived public hash bill. The complete native Build keeps the original twenty-hash envelope, with actual masked demand, allocation, writer, publication, installation and failure histories retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxDynamicKnownBounds (HashRoute)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash (StageHash)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash (ServerHash)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce)

/-- Each actual Stage closure leaf consumes exactly its own public hash allowance; World effects consume zero. -/
theorem stage_query (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage query)).run before).IsQueryBoundP HashRoute
        (if StageHash query then 1 else 0) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.query setup codec route wire sign seed scalar candidate provider nonces]
  cases query with
  | inl effect =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.stage,
      StateT.run, isQueryBoundP_map_iff, StageHash] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.effects effect before.2
  | inr query =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.stage,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.ctx, StateT.run,
      StageHash, isQueryBoundP_query_bind_iff]
    constructor
    · by_cases hit : HashRoute query <;> simp only [hit, ite_true, ite_false, not_false_eq_true, true_or, Nat.zero_lt_succ, or_true]
    · intro reply
      exact isQueryBoundP_pure _ _ _

/-- Closing an adaptive Stage continuation preserves its complete hash bound. -/
theorem stage_program (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (budget : Nat) (bounded : work.IsQueryBoundP StageHash budget)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work)).run before).IsQueryBoundP HashRoute budget := by
  rw [← QueryImpl.simulateQ_compose]
  apply bounded.simulateQ_run_StateT_of_step
  intro query current
  exact stage_query setup codec route wire sign seed scalar candidate provider nonces query current

variable (qSign : Nat) (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
include signing

/-- The actual material-demand callback contributes zero additional public hashes. -/
theorem server_query (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server query)).run before).IsQueryBoundP HashRoute
        (if ServerHash query then 1 else 0) := by
  cases query with
  | inl message =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler, ServerHash, ite_false, RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.bill] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendHash.closed setup wire sign seed scalar candidate provider nonces qSign signing codec route (.inr message) before
  | inr query => exact stage_query setup codec route wire sign seed scalar candidate provider nonces query before

/-- The complete actual Server embedding retains the hash allowance across every adaptive source leaf. -/
theorem server_program (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) A)
    (budget : Nat) (bounded : work.IsQueryBoundP ServerHash budget)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server work)).run before).IsQueryBoundP HashRoute budget := by
  rw [← QueryImpl.simulateQ_compose]
  apply bounded.simulateQ_run_StateT_of_step
  intro query current
  exact server_query setup codec route wire sign seed scalar candidate provider nonces qSign signing query current

variable [primitive : AdapterSealPrimitive.Operations]

/-- One literal compiled native Build, including pin, occupancy, reservation, full record/sign/writer and installation, has at most one twenty public hashes. -/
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
        selectedSlot knownKeys placeholder handle application).run front)).run before).IsQueryBoundP HashRoute 20 := by
  exact server_program setup codec route wire sign seed scalar candidate provider nonces qSign signing _ 20
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerHash.native setup.source view failure allocation erased helper sign writer reservePeer
      selectedSlot knownKeys placeholder qSign signing handle application front) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash.stage_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash.stage_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash.stage_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash.stage_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash.server_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash.server_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash.server_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash.server_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureHash.build
