-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotCold
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotHashState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInstall

/-! The internally initialized compiler prefix retains the actual current cache domain, all old receipt cuts, exact cache dependence of original private counters/passive markers and untouched future known-call histories. Concrete callback updates derive these local properties; they are not caller whole-program premises. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth

/-- Original private record counters read only already retained cache addresses. -/
def RecordLocal {n : Nat} (key : CtxKey) (before : RecordState n) : Prop :=
  Cache.SourceLocal key before.primitive.2 before.primitive.1

/-- The actual current Native keeps both complete original counter and passive-marker dependence local. -/
def NativeLocal {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (key : CtxKey) (before : Native n source P) : Prop :=
  RecordLocal key before.server.world.world ∧
    Cache.SourceLocal key before.server.world.world.primitive.2 before.server.world.recordRequests

/-- All source-side prefix facts are initialized and preserved inside the actual compiled execution. -/
def PrefixInv {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (before : State n source P KemSK) : Prop :=
  Cache.Domain key before.1.1.server.world.world.primitive.2 ctx.2.cache ∧
    StateCaches key ctx.2.cache before ∧ NativeLocal key before.1.1 ∧ Known.Untouched ctx

/-- Every original cold record counter is an actual cache-independent value. -/
theorem known_record_local {n : Nat} (key : CtxKey)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) : RecordLocal key (knownRecord before) :=
  fun _ => rfl

/-- All complete original cold counter/marker values are internally local without a freshness premise. -/
theorem known_native_local {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (key : CtxKey) (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.NativeH n source P) :
    NativeLocal key (knownNative before) := ⟨known_record_local key before.server.world.world, fun _ => rfl⟩

/-- The actual compiler cold carrier internally initializes every prefix component and future known index. -/
theorem cold_prefix_inv {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (before : RegistrationNativeKemServerState.State n source × P) :
    PrefixInv key (0, AdaptiveCtxDynamicKnownKeys.initialSource) (cold (KemSK := KemSK) before) :=
  ⟨Cache.empty_domain key, cold_state_caches key _ before,
    known_native_local key (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coldNativeH before), Known.initial_untouched⟩

/-- The actual hash update freezes its previous counter inputs at the old cut and is local at the new cut. -/
theorem after_public_hash_local {n : Nat} (key : CtxKey) (bytes : Pqxdh.Bytes) (before : RecordState n) :
    RecordLocal key (afterPublicHash bytes before) :=
  Cache.local_restrict (A := PqxdhRecordLiftWorld.Counts) key before.primitive.2 (Cache.touch before.primitive.2 (fun _ => ((), bytes)))
    (fun key cache => { before.primitive.1 key cache with
      uniform := (before.primitive.1 key cache).uniform + Known.hashBill bytes cache })
    (Cache.below_touch key before.primitive.2 (fun _ => ((), bytes)))

/-- The actual counted coin callback retains the previous local counter dependence. -/
theorem add_uniform_local {n : Nat} (key : CtxKey) (before : RecordState n) (bill : Nat)
    (held : RecordLocal key before) : RecordLocal key (addUniform before bill) :=
  Cache.local_post (A := PqxdhRecordLiftWorld.Counts) (B := PqxdhRecordLiftWorld.Counts) key before.primitive.2 before.primitive.1
    (fun _ counts => { counts with uniform := counts.uniform + bill }) held

/-- Every original effect-class charge preserves counter locality at the same cache cut. -/
theorem charge_kind_local {n : Nat} (key : CtxKey) (kind : PqxdhRecordLiftInterface.EffectKind) (before : RecordState n)
    (held : RecordLocal key before) : RecordLocal key (chargeKind kind before) :=
  Cache.local_post (A := PqxdhRecordLiftWorld.Counts) (B := PqxdhRecordLiftWorld.Counts) key before.primitive.2 before.primitive.1
    (fun _ counts => { counts with effects := Function.update counts.effects kind (counts.effects kind + 1) }) held

/-- The original current-only uniform mask preserves every other local counter dependence. -/
theorem mask_record_local {n : Nat} (key : CtxKey) (before : RecordState n)
    (held : RecordLocal key before) : RecordLocal key (maskRecord before) :=
  Cache.local_post (A := PqxdhRecordLiftWorld.Counts) (B := PqxdhRecordLiftWorld.Counts) key before.primitive.2 before.primitive.1 (fun _ counts => { counts with uniform := 0 }) held

/-- The actual hash current-World replacement preserves both complete Native counter/marker localities. -/
theorem replace_hash_native_local {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (held : NativeLocal key before.1.1) :
    NativeLocal key (replaceRecord (afterPublicHash bytes before.1.1.server.world.world) before).1.1 :=
  ⟨after_public_hash_local key bytes before.1.1.server.world.world,
    Cache.local_mono key before.1.1.server.world.world.primitive.2
      (Cache.touch before.1.1.server.world.world.primitive.2 (fun _ => ((), bytes))) before.1.1.server.world.recordRequests
      (Cache.below_touch key before.1.1.server.world.world.primitive.2 (fun _ => ((), bytes))) held.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.RecordLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.RecordLocal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeLocal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.PrefixInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.PrefixInv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.known_record_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.known_record_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.known_native_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.known_native_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_prefix_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_prefix_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_public_hash_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_public_hash_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.add_uniform_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.add_uniform_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.charge_kind_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.charge_kind_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.mask_record_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.mask_record_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_hash_native_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_hash_native_local

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_prefix_inv includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.initial_untouched,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_state_caches,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.known_native_local]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_hash_native_local includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_mono,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.after_public_hash_local]
