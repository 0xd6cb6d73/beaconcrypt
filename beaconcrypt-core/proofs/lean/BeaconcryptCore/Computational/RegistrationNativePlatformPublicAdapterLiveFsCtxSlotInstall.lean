-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotWorldCoins

/-! Actual typed Server and Beacon installation retains every original guard, administrative charge, peer/owner field and primitive/cache coordinate. Both directional Slot kernels are restored only on the source side. No vacancy, source, empty-frame or poststate premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth PqxdhRecordLiftInterface

/-- Every actual capability attempt retains its original class charge, including refusals. -/
def chargeKind {n : Nat} (kind : EffectKind) (before : RecordState n) : RecordState n :=
  { before with primitive := ((fun key cache =>
      let counts := before.primitive.1 key cache
      { counts with effects := Function.update counts.effects kind (counts.effects kind + 1) }),
      before.primitive.2) }

/-- Source interpretation retains the complete original charge and all untouched fields. -/
theorem charge_kind_source {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache)
    (kind : EffectKind) (before : RecordState n) :
    projectRecord key cache (chargeKind kind before) =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH kind (projectRecord key cache before) := rfl

/-- The actual public owner must be in the original initSent state. -/
def beaconReady {n : Nat} (before : RecordState n) (owner : Nat) : Bool :=
  match before.owners[owner]? with
  | some (.inactive .initSent) => true
  | _ => false

/-- Owner lookup and every inactive/established shape keep the exact original readiness decision. -/
theorem beacon_ready_source {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache)
    (before : RecordState n) (owner : Nat) :
    beaconReady before owner = RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconReadyH
      (projectRecord key cache before) owner := by
  simp only [beaconReady, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconReadyH,
    projectRecord, List.getElem?_map]
  cases found : before.owners[owner]? with
  | none => rfl
  | some phase => cases phase with
    | inactive phase => cases phase <;> rfl
    | established shell kernel => rfl

/-- Server installation uses the actual vacant-peer guard and retains the complete charged World on failure. -/
def installServerKernel {n : Nat} (keyId : U64) (binding : PeerBinding) (kernel : Kernel) (before : RecordState n) :
    Bool × RecordState n :=
  let current := chargeKind .administrative before
  match current.server with
  | none => (false, current)
  | some server =>
      if (server.records.server.peers keyId).isNone then
        let peers := Function.update server.records.server.peers keyId
          (some ⟨binding.identity, kernel, binding.associatedArray server.records.server.identity⟩)
        (true, { current with server := some { server with
          records := { server.records with server := { server.records.server with peers := peers } } } })
      else (false, current)

/-- Beacon installation preserves the original initSent guard, shell and previous raw-attempt count. -/
def installBeaconKernel {n : Nat} (owner : Nat) (shell : BeaconShell) (kernel : Kernel) (before : RecordState n) :
    Bool × RecordState n :=
  let current := chargeKind .administrative before
  if beaconReady current owner then
    (true, { current with owners := current.owners.set owner (.established shell kernel) })
  else (false, current)

/-- Actual typed Server installation restores the entire original charged result in both vacancy branches. -/
theorem install_server_source {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache)
    (keyId : U64) (binding : PeerBinding) (kernel : Kernel) (before : RecordState n) :
    Prod.map id (projectRecord key cache) (installServerKernel keyId binding kernel before) =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installServerKernelH keyId binding (projectKernel key kernel)
        (projectRecord key cache before) := by
  cases found : before.server with
  | none =>
      simp [installServerKernel, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installServerKernelH,
        chargeKind, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH, projectRecord, found]
  | some existing =>
      cases vacant : existing.records.server.peers keyId with
      | none =>
          simp [installServerKernel, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installServerKernelH,
            chargeKind, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH, projectRecord,
            RawCtxGenericRoleStorage.mapServer, found, vacant]
          funext kid
          by_cases same : kid = keyId <;> simp [same, RawCtxGenericRoleStorage.mapPeer]
      | some peer =>
          simp [installServerKernel, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installServerKernelH,
            chargeKind, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH, projectRecord,
            RawCtxGenericRoleStorage.mapServer, RawCtxGenericRoleStorage.mapPeer, found, vacant]

/-- Every missing, inactive and established Beacon owner restores its exact original charged result. -/
theorem install_beacon_source {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel) (before : RecordState n) :
    Prod.map id (projectRecord key cache) (installBeaconKernel owner shell kernel before) =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installBeaconKernelH owner shell (projectKernel key kernel)
        (projectRecord key cache before) := by
  cases found : before.owners[owner]? with
  | none =>
      simp [installBeaconKernel, beaconReady, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installBeaconKernelH,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconReadyH,
        chargeKind, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH, projectRecord, found]
  | some phase =>
      cases phase with
      | inactive phase =>
          cases phase <;> simp [installBeaconKernel, beaconReady,
            RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installBeaconKernelH,
            RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconReadyH,
            chargeKind, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH, projectRecord, found,
            projectPhase, List.map_set]
      | established oldShell oldKernel =>
          simp [installBeaconKernel, beaconReady, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installBeaconKernelH,
            RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconReadyH,
            chargeKind, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH, projectRecord, found, projectPhase]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.charge_kind_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.charge_kind_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.beaconReady' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.beaconReady

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.beacon_ready_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.beacon_ready_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installServerKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installServerKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installBeaconKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installBeaconKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_server_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_beacon_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installServerKernel includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installBeaconKernel includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.beaconReady]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installServerKernel excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
