-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeCurrent
import BeaconcryptCore.Computational.RegistrationNativeWeightedContext
/-! Current dynamic ordinary record fees use the actual shared CTX cache and capacity-only writer. No legacy material sampler or static writer replaces them. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives
open PqxdhServerAuthExperiment (Setup Codec)
variable {I KemSK Reader Response P E Value : Type} {base : OracleSpec I}
/-- The actual dynamic writer preserves every reservation outcome and draws no more than its individual byte cap. -/
theorem writer_draws (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (cap : Nat)
    (bounded : ∀ amount state, ((reserve amount).run state).IsTotalQueryBound cap)
    (frame : RawCtxReceive.DecodedFrame) (before : P) :
    ((RegistrationNativePlatformOrdinaryWriter.write reserve frame).run before).IsTotalQueryBound cap := by
  simp only [RegistrationNativePlatformOrdinaryWriter.write]
  cases RegistrationNativePlatformOrdinaryWriter.capacity frame with
  | none => trivial
  | some size =>
    simp only [StateT.run_bind]
    simpa only [Nat.add_zero] using isTotalQueryBound_bind (n₁ := cap) (n₂ := 0)
      (bounded size before) (fun result => by cases result.1 <;> trivial)
/-- Actual counted record primitives pay only shared hashes; deterministic HKDF/AEAD and literal serializers add no random draw. -/
theorem native_draws (setup : Setup base KemSK) (codec : Codec Reader Response)
    (query : RawCtxMixedOwner.NativeSpec.Domain) (before : PqxdhRecordLiftWorld.Primitive) :
    ((PqxdhRecordLiftWorld.primitives setup codec query).run before).IsTotalQueryBound
      (64 * if RawCtxMixedOwner.callKind query = .hash then 1 else 0) := by
  have bounded := PqxdhRecordLiftWorldBudget.primitive_uniform_bound setup codec query before.2
  rw [← PqxdhRecordLiftWorld.countCoin_forget
    ((PqxdhDeploymentNative.primitives setup codec query).run ((), before.2)) before.1.uniform] at bounded
  simpa only [PqxdhRecordLiftWorld.primitives, StateT.run, bind_pure_comp,
    IsTotalQueryBound, isQueryBound_map_iff] using bounded
/-- Source fee of each current dynamic record leaf; hash and writer remain distinct classes. -/
def cost (byteCap : Nat) (query : RawCtxMixedOwner.NativeSpec.Domain) : Nat :=
  64 * (if RawCtxMixedOwner.callKind query = .hash then 1 else 0) +
    byteCap * (if RawCtxMixedOwner.callKind query = .writer then 1 else 0)
/-- The actual persistent record interpreter preserves native/cache/platform state and the dynamic writer fee. -/
theorem primitives_draws (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (byteCap : Nat)
    (bounded : ∀ amount state, ((reserve amount).run state).IsTotalQueryBound byteCap)
    (query : RawCtxMixedOwner.NativeSpec.Domain) (before : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    (((RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve query).run before).run previous).IsTotalQueryBound
      (cost byteCap query) := by
  rcases query with request | (sealing | (opening | (bytes | frame)))
  case inr.inr.inr.inr =>
    rw [RegistrationNativePlatformOrdinaryWorld.writer_joint]
    simpa only [IsTotalQueryBound, isQueryBound_map_iff, cost, RawCtxMixedOwner.callKind,
      reduceCtorEq, ite_false, ite_true, Nat.mul_zero, Nat.mul_one, Nat.zero_add] using
        writer_draws reserve byteCap bounded frame previous
  case inl =>
    simpa only [RegistrationNativePlatformOrdinaryWorld.primitives, StateT.run, StateT.lift,
      bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff, cost, RawCtxMixedOwner.callKind,
      reduceCtorEq, ite_false, Nat.mul_zero, Nat.add_zero] using
        native_draws setup codec (.inl request) before
  case inr.inl =>
    simpa only [RegistrationNativePlatformOrdinaryWorld.primitives, StateT.run, StateT.lift,
      bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff, cost, RawCtxMixedOwner.callKind,
      reduceCtorEq, ite_false, Nat.mul_zero, Nat.add_zero] using
        native_draws setup codec (.inr (.inl sealing)) before
  case inr.inr.inl =>
    simpa only [RegistrationNativePlatformOrdinaryWorld.primitives, StateT.run, StateT.lift,
      bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff, cost, RawCtxMixedOwner.callKind,
      reduceCtorEq, ite_false, Nat.mul_zero, Nat.add_zero] using
        native_draws setup codec (.inr (.inr (.inl opening))) before
  case inr.inr.inr.inl =>
    simpa only [RegistrationNativePlatformOrdinaryWorld.primitives, StateT.run, StateT.lift,
      bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff, cost, RawCtxMixedOwner.callKind,
      reduceCtorEq, ite_false, ite_true, Nat.mul_zero, Nat.add_zero] using
        native_draws setup codec (.inr (.inr (.inr (.inl bytes)))) before
/-- Adaptive actual record programs pay only their actual hash and writer counts; real entry points supply those counts internally. -/
theorem program_draws (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (byteCap : Nat)
    (bounded : ∀ amount state, ((reserve amount).run state).IsTotalQueryBound byteCap)
    (work : OracleComp RawCtxMixedOwner.NativeSpec Value) (hashes writers : Nat)
    (hashBound : work.IsQueryBoundP (fun query => RawCtxMixedOwner.callKind query = .hash) hashes)
    (writerBound : work.IsQueryBoundP (fun query => RawCtxMixedOwner.callKind query = .writer) writers)
    (before : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    (((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) work).run before).run previous).IsTotalQueryBound
      (64 * hashes + byteCap * writers) := by
  have weighted := PqxdhRecordLiftCtxProgramBounds.weighted_add _ _ work _ _
    (PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 64 work hashes hashBound)
    (PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ byteCap work writers writerBound)
  exact RegistrationNativeWeightedContext.run_bound (cost byteCap) (fun _ => 1)
    (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) work _ before previous
    (by
      change PqxdhRecordLiftCtxProgramBounds.Weighted
        (fun query => 64 * (if RawCtxMixedOwner.callKind query = .hash then 1 else 0) +
          byteCap * (if RawCtxMixedOwner.callKind query = .writer then 1 else 0)) work _
      simpa only [mul_ite, Nat.mul_one, Nat.mul_zero] using weighted)
    (primitives_draws setup codec reserve byteCap bounded)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.writer_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.writer_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.native_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.native_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.primitives_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.primitives_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.program_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.program_draws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.native_draws includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorldBudget.primitive_uniform_bound,
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.countCoin_forget]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.primitives_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.writer_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.native_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld.writer_joint]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.program_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeRecordPrimitives.primitives_draws,
  BeaconcryptCore.Computational.RegistrationNativeWeightedContext.run_bound,
  BeaconcryptCore.Computational.PqxdhRecordLiftCtxProgramBounds.weighted_add,
  BeaconcryptCore.Computational.PqxdhRecordLiftCtxProgramBounds.weighted_indicator]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld.primitives includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.primitives,
  BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld.chargeWriter,
  BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWriter.write]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWriter.write includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWriter.capacity,
  BeaconcryptCore.Computational.CborTransport.render]
#guard_full_output_values BeaconcryptCore.Computational.PqxdhRecordLiftWorld.primitives includes [
  BeaconcryptCore.Computational.PqxdhRecordLiftWorld.countCoin,
  BeaconcryptCore.Computational.PqxdhDeploymentNative.primitives]
