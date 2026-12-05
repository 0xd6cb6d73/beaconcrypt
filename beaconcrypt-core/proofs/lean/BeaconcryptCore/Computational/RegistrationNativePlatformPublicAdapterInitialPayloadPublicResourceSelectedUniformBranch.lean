-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecordUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniform
/-! Every actual initial material branch has a source-derived uniform allowance from individual byte reservation, signing and packet reservation samplers. Full native failures and selected nonce stopping remain separate source outcomes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniformBranch
open BeaconcryptCore.Refinement
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_bind weighted_mono)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform (bill)
open RegistrationNativePlatformBoundCompiler (PublicState)
open CtxRomAuth
variable {n : Nat} {P E : Type}
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reserveBytes : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (qSign byteCap packetCap : Nat)
    (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
    (bytesBound : ∀ amount before, ((reserveBytes amount).run before).IsTotalQueryBound byteCap)
    (packetsBound : ∀ amount before, ((reservePackets amount).run before).IsTotalQueryBound packetCap)
local notation "allocation" => RegistrationNativePlatformConcreteSource.rawAllocation reserveBytes
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveBytes
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
include signing bytesBound packetsBound

/-- The complete selected record, writer, response publication and installer have their derived individual sampler bill. -/
theorem selected (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n)
    (placeholder : ratchet.RatchetMaterial) (before : PublicState P) :
    Weighted bill
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected source allocation helper sign writer
        control initial reference placeholder).run before)
      (3 * qSign + 64 + (4 * byteCap + 3 * packetCap)) := by
  have alloc : ∀ vector amount (state : PublicState P),
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (allocation vector amount)).run state).IsTotalQueryBound byteCap := by
    intro vector amount state
    change ((fun result => (result.1, (state.1, result.2))) <$> (allocation vector amount).run state.2).IsTotalQueryBound byteCap
    simpa only [RegistrationNativePlatformConcreteSource.rawAllocation, StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff] using bytesBound amount.val state.2
  have written : ∀ request (state : PublicState P),
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external
        (RegistrationNativePlatformSourceCompletion.writeWith helper request)).run state).IsTotalQueryBound (2 * byteCap) := by
    intro request state
    change ((fun result => (result.1, (state.1, result.2))) <$> (RegistrationNativePlatformSourceCompletion.writeWith helper request).run state.2).IsTotalQueryBound (2 * byteCap)
    simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
      RegistrationNativePlatformPublicExternalBuild.write_bound reserveBytes byteCap bytesBound request state.2
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected
  simp only [StateT.run_bind]
  apply weighted_mono _ _ ((byteCap + 2 * byteCap) + ((3 * qSign + 3 * packetCap) + 64)) _ ?_ (by omega)
  apply weighted_bind _ _ _ (byteCap + 2 * byteCap) ((3 * qSign + 3 * packetCap) + 64)
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniform.ctx_program _ _
      (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecordUniform.record _ _ byteCap (2 * byteCap) alloc written _ _ _ _ before))
  rintro ⟨optional, after⟩
  cases optional with
  | none => trivial
  | some completed =>
    simp only [StateT.run_bind]
    apply weighted_bind _ _ _ (3 * qSign + 3 * packetCap) 64
      (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniform.publish source reservePackets sign qSign packetCap signing packetsBound completed after)
    rintro ⟨published, current⟩
    simpa only [StateT.run_lift, StateT.run_pure, bind_pure_comp, Weighted, isQueryBound_map_iff] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniform.install control reference.slot published

variable [primitive : AdapterSealPrimitive.Operations]

/-- All actual known, nonselected and selected material choices retain the same conservative source uniform bound. -/
theorem branch (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (erased : commitment.CommitmentTranscript)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) (before : PublicState P) :
    Weighted bill
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch source view failure allocation erased helper sign writer
        selectedSlot knownKeys control initial placeholder choice).run before)
      (3 * qSign + 64 + (4 * byteCap + 3 * packetCap)) := by
  cases choice with
  | known output =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, StateT.run_map, Weighted, isQueryBound_map_iff]
    exact RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.source_branch
      source view failure reserveBytes reservePackets erased sign qSign byteCap packetCap signing bytesBound packetsBound control initial (.known output) before
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_left same] using
        selected source reserveBytes reservePackets sign qSign byteCap packetCap signing bytesBound packetsBound control initial reference placeholder before
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_right same, StateT.run_map, Weighted, isQueryBound_map_iff]
      exact RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.source_branch
        source view failure reserveBytes reservePackets erased sign qSign byteCap packetCap signing bytesBound packetsBound control initial
        (.hidden ⟨reference.slot, (knownKeys reference.slot.val, reference.nonce)⟩) before

/-- The private stop coordinate adds no query and retains every actual native result and platform continuation. -/
theorem dispatch (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (erased : commitment.CommitmentTranscript)
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) (before : PublicState P × Bool) :
    Weighted bill
      ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch source view failure allocation erased helper sign writer
        selectedSlot knownKeys control initial placeholder choice).run before)
      (3 * qSign + 64 + (4 * byteCap + 3 * packetCap)) := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch, StateT.run, Weighted, isQueryBound_map_iff] using
    branch source reserveBytes reservePackets sign qSign byteCap packetCap signing bytesBound packetsBound view failure erased
      selectedSlot knownKeys control initial placeholder choice before.1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniformBranch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniformBranch.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniformBranch.selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniformBranch.branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniformBranch.branch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniformBranch.dispatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniformBranch.dispatch
