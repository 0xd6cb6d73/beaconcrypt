-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconAfterAuthentication
/-! The actual moved-InitSent and mandatory-authentication prefix is a literal World-only source program. Failure/abort choices remain separate from the actual post-authentication agreement/open/install continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix
open RegistrationNativeBeaconFrontend (M Owner)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (Quiet)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

noncomputable def prepare (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    M n KemSK source Auxiliary (RustM RegistrationResponseExecutor.ResponseResult) := do
  RegistrationNativeBeaconFrontend.updatePhase index (.aborted aborted)
  simulateQ (RegistrationNativeBeaconFrontend.authentication setup source)
    (RegistrationResponseExecutor.begin pending (match packet with | none => .None | some value => .Some value))

def rejected (owner : Owner source) (reply : Value) : M n KemSK source Auxiliary Value :=
  RegistrationNativeBeaconFrontend.abort owner *> pure reply

/-- The literal early-Aborted owner update and full mandatory authentication are World-only on every reply and failure path. -/
theorem prefix_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    Quiet (prepare (n := n) (Auxiliary := Auxiliary) setup index pending aborted packet (source := source)) := by
  exact bind_quiet _ _ (modify_quiet _) (fun _ =>
    simulate_quiet RegistrationAuthenticationExecutor.Spec _ (authentication_quiet setup) _)

/-- Rejected and failed prefixes retain their exact actual World abort and literal reply without a private KEM call. -/
theorem rejected_quiet (owner : Owner source) (reply : Value) :
    Quiet (rejected owner reply : M n KemSK source Auxiliary Value) :=
  bind_quiet _ _ (abort_quiet _) (fun _ => pure_quiet _)

/-- After a pre-verification rejection (c5ed42a8) the stored pending phase is written back and the reply returned, with no World call. -/
def restored (index : Nat) (owner : Owner source) (reply : Value) : M n KemSK source Auxiliary Value :=
  RegistrationNativeBeaconFrontend.updatePhase index owner.phase *> pure reply

/-- Writing back the stored phase after a rejection makes no private KEM call. -/
theorem restored_quiet (index : Nat) (owner : Owner source) (reply : Value) :
    Quiet (restored index owner reply : M n KemSK source Auxiliary Value) :=
  bind_quiet _ _ (modify_quiet _) (fun _ => pure_quiet _)

noncomputable def sourceChoice (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK)
      (Auxiliary := Auxiliary) (RustM (Option Pqxdh.Bytes)) := match reply with
  | .fail error => RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (rejected owner (.fail error))
  | .div => RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (rejected owner .div)
  | .ok (.Err (.Rejected _)) => RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
      (RegistrationNativeBeaconFrontend.updatePhase index owner.phase *> pure (.ok none))
  | .ok (.Err (.Aborted _)) => RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (rejected owner (.ok none))
  | .ok (.Ok accepted) => RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication setup wire index owner oneTime accepted

noncomputable def factored (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK)
      (Auxiliary := Auxiliary) (RustM (Option Pqxdh.Bytes)) := do
  let owners ← RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
    (get : M n KemSK source Auxiliary (RegistrationNativeBeaconFrontend.State source))
  match owners[index]? with
  | none => pure (.ok none)
  | some owner => match owner.phase with
    | .initSent pending oneTime => match pending.aborted_state with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok aborted => do
          let reply ← RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (prepare setup index pending aborted packet)
          sourceChoice setup wire index owner oneTime reply
    | _ => pure (.ok none)

/-- The original corrected full Finish callback has exactly this moved-state/authentication prefix and post-authentication choice, including all absent owner, malformed response and error paths. -/
theorem source_factor (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish (n := n) (source := source) (E := E) (Auxiliary := Auxiliary)
      setup wire index packet = factored setup wire index packet := by
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.source_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.source_factor
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet
