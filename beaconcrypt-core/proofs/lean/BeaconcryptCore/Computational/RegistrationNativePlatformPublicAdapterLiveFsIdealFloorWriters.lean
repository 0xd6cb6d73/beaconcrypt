-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord

/-! Literal Server kernel birth, guarded installation and actual record publication preserve the installed-peer floor. These local writer laws use the same reached native state and original storage; the complete Build/startup and dispatcher inductions must supply their local inputs internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord (PeerFloor)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open PqxdhRecordLiftInterface
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The actual optional stored Server contains only peers with positive send counters. -/
def RecordFloor (before : RecordState n) : Prop :=
  ∀ current, before.server = some current → PeerFloor current.records.server

/-- The same floor is read through the complete actual native Server getter. -/
theorem native_floor (before : Native n source P) :
    ServerFloorH before ↔ RecordFloor before.server.world.world := by
  simpa only [RecordFloor, PeerFloor] using
    RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.server_table before

/-- The literal Server post-registration birth has already consumed send cell zero. -/
theorem post_birth (nextFirst second : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (kernel : Kernel) (born : postBirth false nextFirst second = ok kernel) :
    1 ≤ kernel.control.send_sequence.val := by
  obtain ⟨actual, formed, _, _, _, sending, _⟩ :=
    ratchet.refined.from_counters_valid (Material := RawCtxSelectedMessageKey.Slot) 1#u64 0#u64 nextFirst second
  change RefinedRatchet.from_counters RawCtxSelectedMessageKey.Slot 1#u64 0#u64 nextFirst second = ok kernel at born
  cases RustM.ok.inj (formed.symm.trans born)
  rw [sending]
  decide

/-- Guarded actual Server installation adds only the supplied positive kernel, preserving every old peer and all failure branches. -/
theorem install (keyId : Std.U64) (binding : PeerBinding) (kernel : Kernel)
    (positive : 1 ≤ kernel.control.send_sequence.val) (before : RecordState n) (held : RecordFloor before) :
    RecordFloor (installServerKernel keyId binding kernel before).2 := by
  intro current present
  cases stored : before.server with
  | none =>
      simp only [installServerKernel, chargeKind, stored] at present
      cases present
  | some original =>
      by_cases vacant : (original.records.server.peers keyId).isNone = true
      · simp only [installServerKernel, chargeKind, stored, vacant, ite_true, Option.some.injEq] at present
        subst current
        intro identifier peer found
        by_cases same : identifier = keyId
        · subst identifier
          simp at found
          subst peer
          exact positive
        · exact held original stored identifier peer (by
            simpa only [Function.update_of_ne same] using found)
      · simp only [installServerKernel, chargeKind, stored, vacant, Bool.false_eq_true,
          ite_false, Option.some.injEq] at present
        subst current
        exact held original stored

/-- The actual typed installation callback supplies exactly that local writer over its complete charged native state. -/
theorem install_word (keyId : Std.U64) (binding : PeerBinding) (kernel : Kernel)
    (positive : 1 ≤ kernel.control.send_sequence.val) (before : State n source P KemSK)
    (held : ServerFloorH before.1.1) (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((installKernelWord keyId binding kernel).run before)) :
    ServerFloorH result.2.1.1 := by
  change result ∈ support (pure ((installServerKernel keyId binding kernel before.1.1.server.world.world).1,
    replaceRecord (installServerKernel keyId binding kernel before.1.1.server.world.world).2 before)) at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  apply (native_floor _).mpr
  exact install keyId binding kernel positive _ ((native_floor _).mp held)

/-- Actual Server record publication installs its returned entire positive peer family over the same reached Word. -/
theorem publish_server (sender : Std.U64)
    (storage : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Records Kernel)
    (held : PeerFloor storage.server) (tag : PqxdhDeploymentInterface.FrameTag) (frames : Frames)
    (before : State n source P KemSK) :
    ServerFloorH (publishServerRecord sender storage tag frames before).1.1 := by
  apply (native_floor _).mpr
  intro current present
  change some ⟨sender, storage⟩ = some current at present
  cases Option.some.inj present
  exact held

/-- Actual Beacon record publication changes no stored Server peer, including its frame journal update. -/
theorem publish_beacon (owner : Nat) (storage : RecordBeacon) (frames : Frames)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1) :
    ServerFloorH (publishBeaconRecord owner storage frames before).1.1 := by
  apply (native_floor _).mpr
  exact (native_floor _).mp held

private theorem server_step_run (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK) :
    (serverRecordStep reserve route decode query).run before =
      (match before.1.1.server.world.world.server with
      | none => match query with
          | .inl _ => pure (none, before)
          | .inr _ => pure (.None, before)
      | some current =>
          (fun result => (result.1.1.1, publishServerRecord current.sender result.1.1.2
            (PqxdhDeploymentNative.serverTag query) result.1.2 result.2)) <$>
            (((serverRecords reserve PqxdhRefinement.absBytes (fun _ => current.sender) route decode query).run
              current.records).run []).run before) := rfl

/-- The complete actual Server record step supplies the returned peer floor internally, before its literal same-state publication. -/
theorem server_step (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK)
    (held : ServerFloorH before.1.1)
    (result : RawCtxServerMixed.SourceSpec.Range query × State n source P KemSK)
    (reached : result ∈ support ((serverRecordStep reserve route decode query).run before)) :
    ServerFloorH result.2.1.1 := by
  rw [server_step_run] at reached
  cases selected : before.1.1.server.world.world.server with
  | none =>
      cases query <;>
        simp only [selected, support_pure, Set.mem_singleton_iff] at reached
      all_goals subst result; exact held
  | some original =>
      simp only [selected, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact publish_server original.sender actual.1.1.2
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord.server reserve PqxdhRefinement.absBytes
          (fun _ => original.sender) route decode query original.records
          ((native_floor _).mp held original selected) [] before actual called)
        (PqxdhDeploymentNative.serverTag query) actual.1.2 actual.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.RecordFloor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.RecordFloor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.native_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.native_floor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.post_birth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.post_birth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.install_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.install_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.publish_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.publish_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.publish_beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.publish_beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.server_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.server_step

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.RecordFloor excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.native_floor includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.server_table]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.post_birth includes [beaconcrypt_core.ratchet.refined.from_counters_valid]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.install excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.install_word includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.install, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.native_floor]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.publish_server includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.native_floor]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.publish_beacon includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.native_floor]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.server_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorRecord.server, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.publish_server]
