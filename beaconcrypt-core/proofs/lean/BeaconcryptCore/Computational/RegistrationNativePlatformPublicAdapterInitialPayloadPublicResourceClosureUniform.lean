-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly
/-! The actual initial Stage and material-demand embeddings retain their weighted source uniform bill through the saved canonical World. The full native Build uses its four literal source leaves, including material cache, allocation, writer, publication and installer failure histories. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxDynamicKnownBounds (UniformRoute)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce)

/-- The literal saved Stage closure retains each genuine public coin and conservative persistent-seed allowance. -/
theorem stage_query (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage query)).run before).IsQueryBoundP UniformRoute
        (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.bill query) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.query setup codec route wire sign seed scalar candidate provider nonces]
  cases query with
  | inl effect =>
    have bounded := RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.effects effect before.2
    have enough : ((if RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.Coin (.inr (.inl effect)) then 1 else 0) +
        (if RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.Install (.inr (.inl effect)) then 64 else 0)) ≤
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.effectBill effect := by
      cases effect with
      | inl coin => simp [RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.Coin,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.Install,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.effectBill, PqxdhRecordLiftInterface.effectKind]
      | inr query => cases query <;> simp [RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.Coin,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.Install,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.Installation,
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.effectBill,
          PqxdhRecordLiftInterface.effectKind]
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.stage, StateT.run, isQueryBoundP_map_iff,
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.bill] using bounded.mono enough
  | inr query =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.stage,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.ctx, StateT.run,
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.bill, isQueryBoundP_query_bind_iff]
    constructor
    · by_cases hit : UniformRoute query <;> simp only [hit, ite_true, ite_false, not_false_eq_true, true_or, Nat.zero_lt_succ, or_true]
    · intro reply
      exact isQueryBoundP_pure _ _ _

/-- Every actual adaptive Stage program keeps its source-tree uniform allowance under the saved closure. -/
theorem stage_program (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (cap : Nat) (bounded : Weighted RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.bill work cap)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage work)).run before).IsQueryBoundP UniformRoute cap := by
  rw [← QueryImpl.simulateQ_compose]
  exact PqxdhRecordLiftCtxBills.run_bound _ UniformRoute _
    (stage_query setup codec route wire sign seed scalar candidate provider nonces) work cap bounded before

variable (qSign qKem : Nat) (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
    (kem : ∀ query before, ((provider query).run before).IsTotalQueryBound qKem)
include signing kem

/-- Genuine material demands retain their full108-byte miss allowance; every other actual Stage request keeps its original source bill. -/
theorem server_query (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server query)).run before).IsQueryBoundP UniformRoute
        (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.bill query) := by
  cases query with
  | inl message =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler,
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.bill,
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.bill] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.closed setup wire sign seed scalar candidate provider nonces qSign qKem signing kem codec route (.inr message) before
  | inr query => exact stage_query setup codec route wire sign seed scalar candidate provider nonces query before

/-- The full actual Server embedding retains its weighted uniform bill and every backend/World result. -/
theorem server_program (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) A)
    (cap : Nat) (bounded : Weighted RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.bill work cap)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server work)).run before).IsQueryBoundP UniformRoute cap := by
  rw [← QueryImpl.simulateQ_compose]
  exact PqxdhRecordLiftCtxBills.run_bound _ UniformRoute _
    (server_query setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing kem) work cap bounded before

variable [primitive : AdapterSealPrimitive.Operations]

/-- The complete actual native Build has its derived public/source uniform bound, with all fallible capacity and source continuations retained. -/
theorem build (mldsa : RegistrationNativeMldsa.Source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (reservePeer : StateT P ProbComp Bool)
    (reserveBytes : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (erased : commitment.CommitmentTranscript)
    (peerCap byteCap packetCap : Nat)
    (peerBound : ∀ before, (reservePeer.run before).IsTotalQueryBound peerCap)
    (bytesBound : ∀ amount before, ((reserveBytes amount).run before).IsTotalQueryBound byteCap)
    (packetsBound : ∀ amount before, ((reservePackets amount).run before).IsTotalQueryBound packetCap)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build setup mldsa sign view failure
        (RegistrationNativePlatformConcreteSource.rawAllocation reserveBytes) reservePeer erased
        (RegistrationNativePlatformConcreteSource.helper reserveBytes) (RegistrationNativePlatformConcreteSource.writer reservePackets)
        selectedSlot knownKeys placeholder handle application).run front)).run before).IsQueryBoundP UniformRoute
      (4 * RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.leafCost qSign peerCap byteCap packetCap) := by
  exact server_program setup codec route wire sign seed scalar candidate provider nonces qSign qKem signing kem _ _
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.native setup.source view failure reservePeer reserveBytes reservePackets erased sign
      selectedSlot knownKeys placeholder qSign peerCap byteCap packetCap signing peerBound bytesBound packetsBound handle application front) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform.stage_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform.stage_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform.stage_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform.stage_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform.server_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform.server_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform.server_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform.server_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceClosureUniform.build
