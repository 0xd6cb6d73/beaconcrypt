-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion
/-! The private first-record Beacon continuation publishes its complete generic receive kernel only after the exact original plaintext and registration-key-id checks. Primitive requests use an interpretation with constant unread chains. Source reconstruction preserves the original opening callback, all optional branches and full external state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate
open RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion
open RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel (Pending kernel)
open RegistrationRecordPrimitives (Spec)
variable {Send Receive : Type}

def unused : RatchetChain := ⟨⟨List.replicate 32 0#u8, by simp⟩⟩

def native (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (agreement : agreement.BeaconAgreement) (pending : Pending Send Receive) : registration.BeaconRecordAead :=
  ⟨agreement, ⟨RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.native send receive pending⟩⟩

def finish (agreement : agreement.BeaconAgreement) (pending : Pending Send Receive)
    (plaintext : core.option.Option (Slice U8)) :
    RustM (core.result.Result (Completed (RefinedRatchet Send Receive RatchetMaterial)) pqxdh.BeaconAborted) := do
  let keyId ← pqxdh.BeaconRegistrationCandidate.server_key_id agreement.candidate
  let rejected ← pqxdh.BeaconAborted.new keyId
  let (entry, opened) ← RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.finish pending plaintext
  afterOpen agreement rejected entry opened

/-- Interpreting both private chains reconstructs the exact source finish and every source refusal/error. -/
theorem finish_source (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (agreement : agreement.BeaconAgreement) (pending : Pending Send Receive)
    (plaintext : core.option.Option (Slice U8)) :
    (native send receive agreement pending).finish plaintext =
      outcome (nativeCompleted (kernel send receive)) (finish agreement pending plaintext) := by
  unfold registration.BeaconRecordAead.finish finish
  rw [outcome_bind]
  congr 1
  funext keyId
  rw [outcome_bind]
  congr 1
  funext rejected
  simp only [native, record_effects.RecordReceiveAead.finish,
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.finish_source, bind_map_left]
  rw [outcome_bind]
  congr 1
  funext produced
  change nativeAfter agreement rejected (kernel send receive produced.1) produced.2 = _
  exact afterOpen_source _ _ _ _ _

def continueWith {Input : Type} (action : RustM Input)
    (next : Input → OracleComp Spec (RustM (core.result.Result
      (Completed (RefinedRatchet Send Receive RatchetMaterial)) pqxdh.BeaconAborted))) :
    OracleComp Spec (RustM (core.result.Result (Completed (RefinedRatchet Send Receive RatchetMaterial)) pqxdh.BeaconAborted)) :=
  match action with
  | .ok value => next value
  | .fail error => pure (.fail error)
  | .div => pure .div

def program (agreement : agreement.BeaconAgreement) (pending : Pending Send Receive) :
    OracleComp Spec (RustM (core.result.Result (Completed (RefinedRatchet Send Receive RatchetMaterial)) pqxdh.BeaconAborted)) :=
  continueWith (native (fun _ => unused) (fun _ => unused) agreement pending).request fun request =>
    match request with
    | .None => pure (finish agreement pending .None)
    | .Some request => do
      let plaintext ← Spec.query (.openAead request)
      pure (finish agreement pending plaintext)

/-- The actual full AEAD branch is this private generic-kernel program before any effectful primitive interpretation. -/
theorem program_source (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (agreement : agreement.BeaconAgreement) (pending : Pending Send Receive) :
    RegistrationBeaconRecordExecutor.program (.AeadRequested (native send receive agreement pending)) =
      outcome (nativeCompleted (kernel send receive)) <$> program agreement pending := by
  rw [RegistrationBeaconRecordExecutor.program]
  unfold program
  have request := RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.request
    send (fun _ => unused) receive (fun _ => unused) pending
  change (RegistrationBeaconRecordExecutor.continueWith
    (RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.native send receive pending).request _) = _
  rw [request]
  change _ = outcome (nativeCompleted (kernel send receive)) <$>
    (continueWith (Send := Send) (Receive := Receive)
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.native
        (fun _ => unused) (fun _ => unused) pending).request _)
  cases actual : (RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.native
    (fun _ => unused) (fun _ => unused) pending).request with
  | fail error | div => rfl
  | ok value =>
    cases value with
    | none =>
      simp only [RegistrationBeaconRecordExecutor.continueWith, continueWith, map_pure]
      exact congrArg pure (finish_source send receive agreement pending .None)
    | some request =>
      simp only [RegistrationBeaconRecordExecutor.continueWith, continueWith, map_bind]
      apply bind_congr
      intro plaintext
      rw [map_pure]
      exact congrArg pure (finish_source send receive agreement pending plaintext)

/-- Arbitrary lawful native callbacks preserve their entire state and actual optional opening response. -/
theorem interpreted {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl Spec m) (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (agreement : agreement.BeaconAgreement) (pending : Pending Send Receive) :
    simulateQ impl (RegistrationBeaconRecordExecutor.program (.AeadRequested (native send receive agreement pending))) =
      outcome (nativeCompleted (kernel send receive)) <$> simulateQ impl (program agreement pending) := by
  rw [program_source, simulateQ_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.finish_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.interpreted
