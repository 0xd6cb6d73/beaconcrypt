-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconErasure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish
/-! The exact source Finish prefix selects the actual owner, moves its phase and performs mandatory response authentication before yielding a root-free agreement instruction. All failed or inactive branches retain the original result and abort effects. This operational factoring omits roots only; it makes no claim that the remaining owner fields are an earlier entropy-safe context. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (WordM frontend)
variable {n : Nat} {I KemSK E Auxiliary : Type} {base : OracleSpec I} {mlSource : RegistrationNativeMldsa.Source}

inductive Prepared (mlSource : RegistrationNativeMldsa.Source) where
  | finished (result : RustM (Option Pqxdh.Bytes))
  | authenticated (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
      (authenticated : registration.AuthenticatedResponse)

noncomputable def choice (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    WordM (n := n) (source := mlSource) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (Prepared mlSource) :=
  match reply with
  | .fail error => Prepared.finished <$>
      frontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.fail error : RustM (Option Pqxdh.Bytes)))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)
  | .div => Prepared.finished <$>
      frontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.div : RustM (Option Pqxdh.Bytes)))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)
  | .ok (.Err (.Rejected _)) => Prepared.finished <$>
      frontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored index owner (.ok none : RustM (Option Pqxdh.Bytes)))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _)
  | .ok (.Err (.Aborted _)) => Prepared.finished <$>
      frontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner (.ok none : RustM (Option Pqxdh.Bytes)))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)
  | .ok (.Ok authenticated) => pure (.authenticated owner oneTime authenticated)

noncomputable def active (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    WordM (n := n) (source := mlSource) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (Prepared mlSource) := do
  let reply ← frontend (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet)
  choice index owner oneTime reply

noncomputable def prepare (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    WordM (n := n) (source := mlSource) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (Prepared mlSource) := do
  let owners ← get
  match owners[index]? with
  | none => pure (.finished (.ok none))
  | some owner => match owner.phase with
    | .initSent pending oneTime => match pending.aborted_state with
      | .fail error => pure (.finished (.fail error))
      | .div => pure (.finished .div)
      | .ok aborted => active setup index owner oneTime pending aborted packet
    | _ => pure (.finished (.ok none))

noncomputable def continueWith (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) : Prepared mlSource → WordM (n := n) (source := mlSource) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (RustM (Option Pqxdh.Bytes))
  | .finished result => pure result
  | .authenticated owner oneTime authenticated =>
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication setup wire index owner oneTime authenticated

/-- Source authentication failures execute their literal abort, and successful authentication proceeds to the literal original agreement with every owner and scalar unchanged. -/
theorem choice_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    (choice (n := n) (E := E) (Auxiliary := Auxiliary) index owner oneTime reply >>= continueWith setup wire index) =
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice setup wire index owner oneTime reply := by
  cases reply with
  | fail error | div => simp only [choice, bind_map_left, continueWith]; rfl
  | ok result => cases result with
    | Err error => cases error <;> (simp only [choice, bind_map_left, continueWith]; rfl)
    | Ok authenticated => simp only [choice, pure_bind, continueWith]; rfl

/-- The full moved-phase and authentication prefix factors directly from the actual source Finish active branch. -/
theorem active_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    (active (n := n) (E := E) (Auxiliary := Auxiliary) setup index owner oneTime pending aborted packet >>= continueWith setup wire index) =
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active setup wire index owner oneTime pending aborted packet := by
  simp only [active, bind_assoc, choice_source, RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active]

/-- The entire actual candidate-free Finish is this source prefix followed by its root-reference admission seam, for every lookup, phase, authentication and failure result. -/
theorem prepare_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    (prepare (n := n) (mlSource := mlSource) (E := E) (Auxiliary := Auxiliary) setup index packet >>= continueWith setup wire index) =
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup wire index packet := by
  unfold prepare RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish
  rw [bind_assoc]
  congr 1
  funext owners
  cases found : owners[index]? with
  | none => simp only [pure_bind, continueWith]
  | some owner =>
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | established completed | aborted control => simp only [phase, pure_bind, continueWith]
    | initSent pending oneTime =>
      simp only [phase]
      cases aborted : pending.aborted_state with
      | fail error | div => simp only [pure_bind, continueWith]
      | ok control =>
        simp only
        exact active_source setup wire index owner oneTime pending control packet

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.choice_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.choice_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.active_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.active_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.prepare_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.prepare_source
