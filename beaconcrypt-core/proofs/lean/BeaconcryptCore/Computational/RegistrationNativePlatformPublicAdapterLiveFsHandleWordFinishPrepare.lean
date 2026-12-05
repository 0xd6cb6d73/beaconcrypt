-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordFinishLayers
/-! The actual Beacon Finish prefix moves InitSent to Aborted before response admission and preserves every authentication outcome. Successful preparation retains the original saved owner and one-time scalar while local state remains outside the persistent root snapshot. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
section FinishPrepare
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value I : Type} {base : OracleSpec I}

/-- Actual rejection advances the physical World owner to Aborted and retains the literal source reply. -/
noncomputable def beaconRejectedH (owner : Owner source) (reply : Value) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value :=
  frontendObservedH (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner reply)
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner reply)

/-- A rejection before the pinned Server signature verifies writes the stored pending phase back at its index and retains the literal source reply, with no World call. -/
noncomputable def beaconRestoredH (index : Nat) (owner : Owner source) (reply : Value) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value :=
  frontendObservedH (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored index owner reply)
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner reply)

/-- The stored-phase write-back is the pure update of the current owner at `index` to the saved phase; the reply and every reached environment and external state are unchanged. -/
theorem beacon_restored_run (index : Nat) (owner : Owner source) (reply : Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconRestoredH (n := n) (P := P) (KemSK := KemSK) index owner reply).run owners).run environment).run before) =
      pure (((reply, match owners[index]? with
        | none => owners
        | some current => owners.set index {current with phase := owner.phase}), environment), before) := by
  rfl

/-- Every failure, divergence or post-verification abort executes the actual abort path; a pre-verification rejection restores the stored pending phase, so the Beacon stays pending. -/
noncomputable def prepareChoiceH (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) (Prepared source) :=
  match reply with
  | .fail error => Prepared.finished <$> beaconRejectedH owner (.fail error : RustM (Option Pqxdh.Bytes))
  | .div => Prepared.finished <$> beaconRejectedH owner (.div : RustM (Option Pqxdh.Bytes))
  | .ok (.Err (.Rejected _)) => Prepared.finished <$> beaconRestoredH index owner (.ok none : RustM (Option Pqxdh.Bytes))
  | .ok (.Err (.Aborted _)) => Prepared.finished <$> beaconRejectedH owner (.ok none : RustM (Option Pqxdh.Bytes))
  | .ok (.Ok authenticated) => pure (.authenticated owner oneTime authenticated)

/-- Original response admission runs after the local terminal phase move, using the exact pin-bound authentication controller. -/
noncomputable def prepareActiveH (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) (Prepared source) := do
  let reply ← frontendObservedH
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet)
  prepareChoiceH index owner oneTime reply

/-- Complete source preparation retains missing-owner, wrong-phase and aborted-state failure branches verbatim. -/
noncomputable def prepareFinishH (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) (Prepared source) := do
  let owners ← get
  match owners[index]? with
  | none => pure (.finished (.ok none))
  | some owner => match owner.phase with
    | .initSent pending oneTime => match pending.aborted_state with
      | .fail error => pure (.finished (.fail error))
      | .div => pure (.finished .div)
      | .ok aborted => prepareActiveH setup index owner oneTime pending aborted packet
    | _ => pure (.finished (.ok none))

end FinishPrepare
#guard_full_output_values prepareActiveH includes [
  RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare,
  RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet]
#guard_full_output_values prepareFinishH includes [beaconRejectedH, beaconRestoredH]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRejectedH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRejectedH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRestoredH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRestoredH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beacon_restored_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beacon_restored_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareChoiceH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareChoiceH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareActiveH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareActiveH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareFinishH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareFinishH
