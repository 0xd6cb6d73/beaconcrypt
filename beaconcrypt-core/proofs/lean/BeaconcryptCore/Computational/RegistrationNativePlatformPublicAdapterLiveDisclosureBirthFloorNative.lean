-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryExperiment
/-! Actual native ordinary callbacks preserve every Server sending-counter lower bound through their real World address and both physical state layers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorNative
open RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorWorld (WorldFloor)
private theorem map_apply {m : Type → Type} [Monad m] [LawfulMonad m] {S X Y : Type}
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before :=
  StateT.run_map f work before
variable {n : Nat} {I KemSK P E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (wire : RegistrationNativeWire.Wire)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
variable (floor : Nat)

abbrev Bounded (before : RegistrationNativeExperiment.State n KemSK source) :=
  WorldFloor floor before.server.world.world.1


theorem world (work : RegistrationNativePlatformOrdinaryWorld.M n P A)
    (keeps : ∀ before after previous next reply,
      WorldFloor floor before →
      ((reply, after), next) ∈ support ((work.run before).run previous) →
      WorldFloor floor after)
    (before after : RegistrationNativeExperiment.State n KemSK source) (previous next : P) (reply : A)
    (invariant : Bounded floor before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryExperiment.world work).run before).run previous)) :
    Bounded floor after := by
  simp only [StateT.run, RegistrationNativePlatformOrdinaryExperiment.world, map_apply] at supported
  change ((reply, after), next) ∈ support
    ((fun result => ((result.1.1, RegistrationNativePlatformOrdinaryExperiment.replaceWorld before result.1.2), result.2)) <$>
      ((work.run before.server.world.world.1).run previous)) at supported
  rw [support_map] at supported
  obtain ⟨performed, actual, same⟩ := supported
  have equal : after = RegistrationNativePlatformOrdinaryExperiment.replaceWorld before performed.1.2 :=
    (congrArg (fun result => result.1.2) same).symm
  rw [equal]
  exact keeps _ _ _ _ _ invariant actual


theorem record (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before after : RegistrationNativeExperiment.State n KemSK source) (previous next : P)
    (reply : (PqxdhRecordLiftInterface.RecordSpec .O).Range query)
    (invariant : Bounded floor before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryExperiment.record setup wire reserve route query source).run before).run previous)) :
    Bounded floor after := by
  have actual (selected : PqxdhRecordLiftInterface.RecordQuery)
      (value : (PqxdhRecordLiftInterface.RecordSpec .O).Range selected)
      (called : ((value, after), next) ∈ support
        (((RegistrationNativePlatformOrdinaryExperiment.world
          (RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire)
            reserve route (.inr (.inr selected)))).run before).run previous)) :
      Bounded floor after :=
    world floor _
      (fun first last prior later returned held step =>
        RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorWorld.record setup
          (RegistrationNativeWire.ledgerCodec wire) reserve route selected floor
          first last prior later returned held step) before after previous next value invariant called
  cases query with
  | inl selected => exact actual (.inl selected) reply supported
  | inr selected =>
    rcases selected with ⟨owner, selected⟩
    cases selected with
    | inl plaintext =>
      cases found : before.beacons[owner]? with
      | none =>
        simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, found] at supported
        change ((reply, after), next) ∈ support (pure ((none, before), previous) : ProbComp _) at supported
        rw [mem_support_pure_iff] at supported
        cases supported
        exact invariant
      | some selected =>
        simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, found] at supported
        exact actual (.inr (selected.worldOwner, .inl plaintext)) reply supported
    | inr raw =>
      cases found : before.beacons[owner]? with
      | none =>
        simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, found] at supported
        change ((reply, after), next) ∈ support (pure ((.None, before), previous) : ProbComp _) at supported
        rw [mem_support_pure_iff] at supported
        cases supported
        exact invariant
      | some selected =>
        simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, found] at supported
        exact actual (.inr (selected.worldOwner, .inr raw)) reply supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorNative.world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorNative.world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorNative.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorNative.record
