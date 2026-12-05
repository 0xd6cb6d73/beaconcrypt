-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRouting

/-! Actual counted uniform draws, public hashing and the concrete presence and owner-lifecycle World callbacks preserve the installed Server floor. Every callback retains its complete original reached state and original mask; installation is handled separately by its actual writer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters (RecordFloor native_floor)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

/-- The actual counted sampler changes only its original primitive uniform coordinate. -/
theorem sampled_floor (work : ProbComp A) (before : RecordState n) (held : RecordFloor before)
    (result : A × RecordState n) (reached : result ∈ support ((sampled work).run before)) :
    RecordFloor result.2 := by
  simp only [sampled, StateT.run, mem_support_bind_iff] at reached
  obtain ⟨actual, _, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact held

/-- The actual public hash changes only its original primitive counts and cache. -/
theorem hash_floor (bytes : Pqxdh.Bytes) (before : RecordState n) (held : RecordFloor before)
    (result : CtxDigest × RecordState n) (reached : result ∈ support ((publicHash bytes).run before)) :
    RecordFloor result.2 := by
  simp only [publicHash, StateT.run, mem_support_bind_iff] at reached
  obtain ⟨actual, _, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact held

private theorem masked_effect (query : (EnvEffects n).Domain) (before : State n source P KemSK)
    (body : ∀ actual ∈ support ((effects query).run before.1.1.server.world.world), RecordFloor actual.2)
    (result : (EnvEffects n).Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries query).run before)) :
    ServerFloorH result.2.1.1 := by
  dsimp only [Component.World.maskedQueries, Component.finishNative, StateT.run] at reached
  rw [support_map] at reached
  obtain ⟨masked, called, rfl⟩ := reached
  change masked ∈ support ((worldWork (effects query)).run before) at called
  rw [world_work_run, support_map] at called
  obtain ⟨actual, ran, rfl⟩ := called
  exact (native_floor _).mpr (body actual ran)

/-- An original uniform World callback retains the floor through its charge, actual draw and current-only mask. -/
theorem uniform (coin : unifSpec.Domain) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : unifSpec.Range coin × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inl coin)).run before)) :
    ServerFloorH result.2.1.1 := by
  apply masked_effect (.inl coin) before ?_ result reached
  intro actual ran
  change actual ∈ support ((sampled (unifSpec.query coin : ProbComp _)).run
    (chargeKind (effectKind (n := n) (.inl coin)) before.1.1.server.world.world)) at ran
  exact sampled_floor (unifSpec.query coin : ProbComp _)
    (chargeKind (effectKind (n := n) (.inl coin)) before.1.1.server.world.world)
    ((native_floor _).mp held) actual ran

/-- An original public hash World callback retains the floor through its charge and current-only mask. -/
theorem public_hash (bytes : Pqxdh.Bytes) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : CtxDigest × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inr (.hash bytes))).run before)) :
    ServerFloorH result.2.1.1 := by
  apply masked_effect (.inr (.hash bytes)) before ?_ result reached
  intro actual ran
  change actual ∈ support ((publicHash bytes).run
    (chargeKind (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world)) at ran
  exact hash_floor bytes
    (chargeKind (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world)
    ((native_floor _).mp held) actual ran

/-- The original peer-presence reply leaves every stored peer unchanged. -/
theorem peer_present (keyId : Std.U64) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inr (.peerPresent keyId))).run before)) :
    ServerFloorH result.2.1.1 := by
  apply masked_effect (.inr (.peerPresent keyId)) before ?_ result reached
  intro actual ran
  simp only [effects, capability, StateT.run, support_pure, Set.mem_singleton_iff] at ran
  subst actual
  exact (native_floor _).mp held

/-- The original owner-presence reply leaves the optional stored Server unchanged. -/
theorem owner_present (owner : Nat) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inr (.ownerPresent owner))).run before)) :
    ServerFloorH result.2.1.1 := by
  apply masked_effect (.inr (.ownerPresent owner)) before ?_ result reached
  intro actual ran
  simp only [effects, capability, StateT.run, support_pure, Set.mem_singleton_iff] at ran
  subst actual
  exact (native_floor _).mp held

/-- Appending an inactive Beacon changes no stored Server peer. -/
theorem append_owner (sender : Std.U64) (identity : RawCtxServerRouting.Identity) (phase : InactivePhase)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Nat × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inr (.appendOwner sender identity phase))).run before)) :
    ServerFloorH result.2.1.1 := by
  apply masked_effect (.inr (.appendOwner sender identity phase)) before ?_ result reached
  intro actual ran
  simp only [effects, capability, StateT.run, support_pure, Set.mem_singleton_iff] at ran
  subst actual
  exact (native_floor _).mp held

/-- Every legal, refused or missing-owner lifecycle advance leaves the optional Server unchanged. -/
theorem advance_owner (owner : Nat) (phase : InactivePhase) (before : State n source P KemSK)
    (held : ServerFloorH before.1.1) (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((Component.World.maskedQueries (.inr (.advanceOwner owner phase))).run before)) :
    ServerFloorH result.2.1.1 := by
  apply masked_effect (.inr (.advanceOwner owner phase)) before ?_ result reached
  intro actual ran
  dsimp only [effects, capability, StateT.run] at ran
  cases selected : before.1.1.server.world.world.owners[owner]? with
  | none =>
      simp only [chargeKind, selected, support_pure, Set.mem_singleton_iff] at ran
      subst actual
      exact (native_floor _).mp held
  | some current =>
      cases current with
      | inactive previous =>
          by_cases legal : PqxdhRecordLiftWorld.LegalAdvance previous phase
          · simp only [chargeKind, selected, legal, ite_true, support_pure, Set.mem_singleton_iff] at ran
            subst actual
            exact (native_floor _).mp held
          · simp only [chargeKind, selected, legal, ite_false, support_pure, Set.mem_singleton_iff] at ran
            subst actual
            exact (native_floor _).mp held
      | established shell kernel =>
          simp only [chargeKind, selected, support_pure, Set.mem_singleton_iff] at ran
          subst actual
          exact (native_floor _).mp held

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.sampled_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.sampled_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.sampled_floor includes [
  mem_support_bind_iff]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.hash_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.hash_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.hash_floor includes [
  mem_support_bind_iff]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.uniform

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.uniform includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.sampled_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.public_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.public_hash

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.public_hash includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.hash_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.peer_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.peer_present

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.peer_present includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.native_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.owner_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.owner_present

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.owner_present includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.native_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.append_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.append_owner

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.append_owner includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.native_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.advance_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.advance_owner

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.advance_owner includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.native_floor]
