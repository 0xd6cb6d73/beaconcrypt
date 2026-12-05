-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniformBranch
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServer
import BeaconcryptCore.Computational.RegistrationNativePlatformServerFrontendRequestBounds
/-! The actual five-request Server Build has an explicit source uniform bill from its genuine material cache, capacity-only peer and byte reservations, signing and packet writer samplers. Every one-use token, missing-handle and source failure branch remains in the literal native tree. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform
open BeaconcryptCore.Refinement
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_mono weighted_indicator weighted_run)
open RegistrationNativePlatformBoundCompiler (PublicState)
open CtxRomAuth
variable {n : Nat} {P E A : Type}

noncomputable def bill : (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).Domain → Nat
  | .inl _ => 108
  | .inr query => RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.bill query

def leafCost (qSign peerCap byteCap packetCap : Nat) : Nat :=
  108 + (3 * qSign + 64 + (4 * byteCap + 3 * packetCap)) + peerCap

/-- The literal Stage embedding preserves its actual weighted source uniform allowance. -/
theorem stage (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) A)
    (cap : Nat) (bounded : Weighted RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.bill work cap) :
    Weighted bill (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage work) cap := by
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate _ bill _ work cap bounded
  intro query
  exact RegistrationNativeWeightedContext.query_bound (source := RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) bill (.inr query)

private theorem adHash (pending : registration.ServerAdHash) (before : PublicState P) :
    Weighted (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.bill (n := n))
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
        (RegistrationNativePlatformServerRestrictedService.adHash pending)).run before) 0 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
    RegistrationNativePlatformServerRestrictedService.adHash RegistrationServerAdHash.runWith
  cases requested : pending.request with
  | fail error | div => trivial
  | ok request =>
    simp only [StateT.run, bind_pure_comp]
    change Weighted _ (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.effects
      ((fun digest => (pending.resume (.Some (RegistrationAuthenticationShared.digestArray digest)), before)) <$>
        (((RegistrationNativePlatformEffectCompiler.Spec n).query
          (.inl (.inr (.hash (RegistrationInputs.hashBytes request))))) : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) _))) 0
    simpa only [simulateQ_map, Weighted, isQueryBound_map_iff, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.sourceBill,
      RegistrationNativePlatformNativeBuildBills.effectCost, PqxdhRecordLiftInterface.effectKind,
      RegistrationNativePlatformPublicExternalBuild.IsExternal, reduceCtorEq, ite_false, Nat.mul_zero, Nat.zero_add] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.effects (n := n)
        (.inl (.inr (.hash (RegistrationInputs.hashBytes request))))

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (reserve : StateT P ProbComp Bool)
    (reserveBytes : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (erased : commitment.CommitmentTranscript)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (placeholder : ratchet.RatchetMaterial)
    (qSign peerCap byteCap packetCap : Nat)
    (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
    (peerBound : ∀ before, (reserve.run before).IsTotalQueryBound peerCap)
    (bytesBound : ∀ amount before, ((reserveBytes amount).run before).IsTotalQueryBound byteCap)
    (packetsBound : ∀ amount before, ((reservePackets amount).run before).IsTotalQueryBound packetCap)
local notation "allocation" => RegistrationNativePlatformConcreteSource.rawAllocation reserveBytes
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveBytes
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
include signing peerBound bytesBound packetsBound

/-- Every actual Build leaf has its derived material, primitive and external source uniform ceiling. -/
theorem target (query : RegistrationNativePlatformServerFrontendProgram.Spec.Domain) (before : PublicState P × Bool) :
    Weighted bill
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n) source view failure allocation erased helper sign writer reserve
        selectedSlot knownKeys placeholder query).run before)
      (leafCost qSign peerCap byteCap packetCap) := by
  cases query with
  | pin current =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain, StateT.run,
      simulateQ_map, Weighted, isQueryBound_map_iff]
    apply weighted_mono _ _ 0 _ ?_ (Nat.zero_le _)
    apply stage
    exact (show Weighted RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.bill
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
        (RegistrationNativePlatformServerRestrictedService.pin current)).run before.1) 0 from by trivial)
  | adHash pending =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain, StateT.run,
      simulateQ_map, Weighted, isQueryBound_map_iff]
    apply weighted_mono _ _ 0 _ ?_ (Nat.zero_le _)
    exact stage _ 0 (adHash pending before.1)
  | reserve =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.retain, StateT.run,
      simulateQ_map, Weighted, isQueryBound_map_iff]
    apply weighted_mono _ _ peerCap _ ?_ (by unfold leafCost; omega)
    apply stage
    apply RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.lower
    have coins := RegistrationNativePlatformNativeBuildBills.compile_zero (n := n) .coin reserve before.1.2
    have admin := RegistrationNativePlatformNativeBuildBills.compile_zero (n := n) .administrative reserve before.1.2
    have external := RegistrationNativePlatformPublicExternalBuild.compile_bound (n := n) reserve peerCap peerBound before.1.2
    simpa only [RegistrationNativePlatformBoundCompiler.liftPlatform, StateT.run, Weighted, isQueryBound_map_iff, Nat.mul_zero, Nat.zero_add] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.source_budget _ _ _ _ coins admin external
  | present keyId =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run_lift,
      bind_pure_comp, Weighted, isQueryBound_map_iff]
    apply weighted_mono _ _ 64 _ (RegistrationNativeWeightedContext.query_bound bill (.inr (.inl (.inr (.peerPresent keyId)))))
    unfold leafCost
    omega
  | service control initial message =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run_bind,
      StateT.run_lift, bind_pure_comp, bind_map_left]
    rw [Weighted, isQueryBound_query_bind_iff]
    refine ⟨by simp only [bill, leafCost]; omega, ?_⟩
    intro choice
    cases choice with
    | none => trivial
    | some choice =>
      apply weighted_mono _ _ (3 * qSign + 64 + (4 * byteCap + 3 * packetCap)) _ ?_ (by simp only [bill, leafCost]; omega)
      apply stage
      exact RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniformBranch.dispatch source reserveBytes reservePackets sign qSign byteCap packetCap signing bytesBound packetsBound
        view failure erased selectedSlot knownKeys control initial placeholder choice before

private theorem target_nonpin (query : RegistrationNativePlatformServerFrontendProgram.Spec.Domain)
    (before : PublicState P × Bool) :
    Weighted bill
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n) source view failure allocation erased helper sign writer reserve
        selectedSlot knownKeys placeholder query).run before)
      (if RegistrationNativePlatformServerFrontendRequestBounds.NonPin query then leafCost qSign peerCap byteCap packetCap else 0) := by
  cases query with
  | pin current => trivial
  | adHash pending => exact target source view failure reserve reserveBytes reservePackets erased sign selectedSlot knownKeys placeholder qSign peerCap byteCap packetCap signing peerBound bytesBound packetsBound (.adHash pending) before
  | reserve => exact target source view failure reserve reserveBytes reservePackets erased sign selectedSlot knownKeys placeholder qSign peerCap byteCap packetCap signing peerBound bytesBound packetsBound .reserve before
  | present keyId => exact target source view failure reserve reserveBytes reservePackets erased sign selectedSlot knownKeys placeholder qSign peerCap byteCap packetCap signing peerBound bytesBound packetsBound (.present keyId) before
  | service control initial message => exact target source view failure reserve reserveBytes reservePackets erased sign selectedSlot knownKeys placeholder qSign peerCap byteCap packetCap signing peerBound bytesBound packetsBound (.service control initial message) before

/-- The complete five-request controller charges only four non-pin leaves at the original individual allowance, including all cancellation and native failures. -/
theorem build (handle : Nat) (application : Option (Slice U8)) (front : RegistrationServerMaterialFrontend.State)
    (before : PublicState P × Bool) :
    Weighted bill
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.build (n := n) source view failure allocation erased helper sign writer reserve
        selectedSlot knownKeys placeholder handle application front).run before)
      (4 * leafCost qSign peerCap byteCap packetCap) := by
  apply weighted_run
    (fun query => if RegistrationNativePlatformServerFrontendRequestBounds.NonPin query then leafCost qSign peerCap byteCap packetCap else 0) bill _ _ _ before
  · simpa only [Nat.mul_comm] using weighted_indicator RegistrationNativePlatformServerFrontendRequestBounds.NonPin
      (leafCost qSign peerCap byteCap packetCap)
      ((RegistrationNativePlatformServerFrontendProgram.program handle application).run front) 4
      (RegistrationNativePlatformServerFrontendRequestBounds.program_nonpin handle application front)
  · intro query current
    exact target_nonpin source view failure reserve reserveBytes reservePackets erased sign selectedSlot knownKeys placeholder
      qSign peerCap byteCap packetCap signing peerBound bytesBound packetsBound query current

/-- Literal native Build response projection adds no query and retains the complete platform, receipt and one-use token state. -/
theorem native {mldsa : RegistrationNativeMldsa.Source} (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicFrontend.State mldsa P × Bool) :
    Weighted bill
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native (n := n) source view failure allocation erased helper sign writer reserve
        selectedSlot knownKeys placeholder handle application).run before)
      (4 * leafCost qSign peerCap byteCap packetCap) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native, StateT.run, Weighted, isQueryBound_map_iff]
  exact build source view failure reserve reserveBytes reservePackets erased sign selectedSlot knownKeys placeholder
    qSign peerCap byteCap packetCap signing peerBound bytesBound packetsBound handle application before.1.1.server
      ((before.1.1.environment.receipts, before.1.2), before.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.stage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceServerUniform.native
