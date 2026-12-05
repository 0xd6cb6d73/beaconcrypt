-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryExperiment
/-! Actual native ordinary callbacks retain every registered root-relative stream position. Beacon public lookup uses its literal stored World address; missing owners leave the complete native state unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageNative
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld (PositionedWorld)
private theorem map_apply {m : Type → Type} [Monad m] [LawfulMonad m] {S X Y : Type}
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before :=
  StateT.run_map f work before
variable {n : Nat} {I KemSK P E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (wire : RegistrationNativeWire.Wire)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
variable (serverOrigins : U64 → ratchet.RatchetChain × ratchet.RatchetChain)
variable (beaconOrigins : Nat → ratchet.RatchetChain × ratchet.RatchetChain)

abbrev Positioned (before : RegistrationNativeExperiment.State n KemSK source) :=
  PositionedWorld setup serverOrigins beaconOrigins before.server.world.world.1

/-- Replacing only the literal current World transports all registered material positions through the native shell. -/
theorem world (work : RegistrationNativePlatformOrdinaryWorld.M n P A)
    (keeps : ∀ before after previous next reply,
      PositionedWorld setup serverOrigins beaconOrigins before →
      ((reply, after), next) ∈ support ((work.run before).run previous) →
      PositionedWorld setup serverOrigins beaconOrigins after)
    (before after : RegistrationNativeExperiment.State n KemSK source) (previous next : P) (reply : A)
    (invariant : Positioned setup serverOrigins beaconOrigins before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryExperiment.world work).run before).run previous)) :
    Positioned setup serverOrigins beaconOrigins after := by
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

/-- All four actual current record callback classes preserve every established stream, including absent public Beacon handles. -/
theorem record (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before after : RegistrationNativeExperiment.State n KemSK source) (previous next : P)
    (reply : (PqxdhRecordLiftInterface.RecordSpec .O).Range query)
    (invariant : Positioned setup serverOrigins beaconOrigins before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryExperiment.record setup wire reserve route query source).run before).run previous)) :
    Positioned setup serverOrigins beaconOrigins after := by
  have actual (selected : PqxdhRecordLiftInterface.RecordQuery)
      (value : (PqxdhRecordLiftInterface.RecordSpec .O).Range selected)
      (called : ((value, after), next) ∈ support
        (((RegistrationNativePlatformOrdinaryExperiment.world
          (RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire)
            reserve route (.inr (.inr selected)))).run before).run previous)) :
      Positioned setup serverOrigins beaconOrigins after :=
    world setup serverOrigins beaconOrigins _
      (fun first last prior later returned held step =>
        RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.record setup
          (RegistrationNativeWire.ledgerCodec wire) reserve route selected serverOrigins beaconOrigins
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

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageNative
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageNative.world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageNative.world
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageNative.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageNative.record
