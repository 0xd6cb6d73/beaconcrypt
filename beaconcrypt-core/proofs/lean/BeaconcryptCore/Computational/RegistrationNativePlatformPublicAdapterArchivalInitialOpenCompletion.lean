-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel
/-! The Beacon's actual post-opening admission inspects the original plaintext, key-id prefix and agreement binding. It carries arbitrary private kernel payloads without inspecting them. Every rejection, Rust failure and divergence is preserved by native reconstruction. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion
variable {A B X K : Type}

structure Completed (K : Type) where
  control : pqxdh.BeaconEstablished
  binding : session.SessionBinding
  kernel : K
  application : Slice U8

def successful (change : A → B) : core.result.Result A pqxdh.BeaconAborted → core.result.Result B pqxdh.BeaconAborted
  | .Ok value => .Ok (change value)
  | .Err aborted => .Err aborted

def outcome (change : A → B) : RustM (core.result.Result A pqxdh.BeaconAborted) → RustM (core.result.Result B pqxdh.BeaconAborted)
  | .ok value => .ok (successful change value)
  | .fail error => .fail error
  | .div => .div

theorem outcome_bind (change : A → B) (action : RustM X)
    (next : X → RustM (core.result.Result A pqxdh.BeaconAborted)) :
    outcome change (do let value ← action; next value) =
      (do let value ← action; outcome change (next value)) := by
  cases action <;> rfl

def nativeCompleted (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (value : Completed K) : registration.CompletedBeacon :=
  ⟨value.control, value.binding, interpret value.kernel, value.application⟩

def afterOpen (agreement : agreement.BeaconAgreement) (rejected : pqxdh.BeaconAborted)
    (kernel : K) (opened : core.option.Option (record.OpenedRecord (Slice U8))) :
    RustM (core.result.Result (Completed K) pqxdh.BeaconAborted) := do
  match opened with
  | core.option.Option.None => ok (core.result.Result.Err rejected)
  | core.option.Option.Some or =>
    let i1 ← core.slice.Slice.len or.plaintext
    if i1 <= pqxdh.REGISTRATION_KEY_ID_BINDING_SIZE
    then ok (core.result.Result.Err rejected)
    else
      let («prefix», application) ←
        core.slice.Slice.split_at or.plaintext
          pqxdh.REGISTRATION_KEY_ID_BINDING_SIZE
      let r ←
        core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from
          8#usize core.U8.Insts.CoreMarkerCopy «prefix»
      match r with
      | core.result.Result.Ok prefix1 =>
        let r1 ←
          pqxdh.authenticate_registration_key_id_binding
            agreement.candidate or.key_id prefix1
        match r1 with
        | core.result.Result.Ok authenticated =>
          let i2 ←
            pqxdh.AuthenticatedBeaconRegistration.assigned_key_id authenticated
          let binding ←
            session.CompletedRegistrationBinding.finish agreement.binding i2
          let be ← pqxdh.beacon_commit authenticated
          ok (core.result.Result.Ok
            { control := be, binding, kernel, application })
        | core.result.Result.Err _ => ok (core.result.Result.Err rejected)
      | core.result.Result.Err _ => ok (core.result.Result.Err rejected)


def nativeAfter (agreement : agreement.BeaconAgreement) (rejected : pqxdh.BeaconAborted)
    (kernel : ratchet.concrete.ConcreteRatchetKernel) (opened : core.option.Option (record.OpenedRecord (Slice U8))) :
    RustM (core.result.Result registration.CompletedBeacon pqxdh.BeaconAborted) := do
  match opened with
  | core.option.Option.None => ok (core.result.Result.Err rejected)
  | core.option.Option.Some or =>
    let i1 ← core.slice.Slice.len or.plaintext
    if i1 <= pqxdh.REGISTRATION_KEY_ID_BINDING_SIZE
    then ok (core.result.Result.Err rejected)
    else
      let («prefix», application) ←
        core.slice.Slice.split_at or.plaintext
          pqxdh.REGISTRATION_KEY_ID_BINDING_SIZE
      let r ←
        core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from
          8#usize core.U8.Insts.CoreMarkerCopy «prefix»
      match r with
      | core.result.Result.Ok prefix1 =>
        let r1 ←
          pqxdh.authenticate_registration_key_id_binding
            agreement.candidate or.key_id prefix1
        match r1 with
        | core.result.Result.Ok authenticated =>
          let i2 ←
            pqxdh.AuthenticatedBeaconRegistration.assigned_key_id authenticated
          let binding ←
            session.CompletedRegistrationBinding.finish agreement.binding i2
          let be ← pqxdh.beacon_commit authenticated
          ok (core.result.Result.Ok
            { control := be, binding, kernel, application })
        | core.result.Result.Err _ => ok (core.result.Result.Err rejected)
      | core.result.Result.Err _ => ok (core.result.Result.Err rejected)


/-- Every actual plaintext and prefix validation uses the same source operations, changing only the successful carried kernel's type. -/
theorem afterOpen_source (interpret : K → ratchet.concrete.ConcreteRatchetKernel)
    (agreement : agreement.BeaconAgreement) (rejected : pqxdh.BeaconAborted)
    (kernel : K) (opened : core.option.Option (record.OpenedRecord (Slice U8))) :
    nativeAfter agreement rejected (interpret kernel) opened =
      outcome (nativeCompleted interpret) (afterOpen agreement rejected kernel opened) := by
  cases opened with
  | none => rfl
  | some record =>
    simp only [nativeAfter, afterOpen]
    repeat' first | rw [outcome_bind] | congr 1; funext value | split
    all_goals first
      | rfl
      | rcases value with ⟨header, application⟩
        simp only [Aeneas.Std.uncurry]
        repeat' first | rw [outcome_bind] | congr 1; funext value | split
        all_goals rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome_bind' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome_bind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen_source
