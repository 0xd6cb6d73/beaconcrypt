-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial
/-! The actual initial and ratchet KDF callbacks stop at the first AEAD capability. Every Rust failure, divergence and source refusal is retained before the dynamic seal/hash/write suffix. This cut adds no query and makes no probabilistic independence assertion. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore
variable {m : Type → Type} [Monad m] {A B : Type}
abbrev Result (A : Type) := core.result.Result A pqxdh.ServerState

def continueResult (outcome : RustM (Result A)) (next : A → m (RustM (Result B))) : m (RustM (Result B)) :=
  match outcome with
  | .ok (.Ok value) => next value
  | .ok (.Err previous) => pure (.ok (.Err previous))
  | .fail error => pure (.fail error)
  | .div => pure .div

def continueWith (outcome : RustM A) (next : A → m (RustM (Result B))) : m (RustM (Result B)) :=
  match outcome with
  | .ok value => next value
  | .fail error => pure (.fail error)
  | .div => pure .div

def ratchet (records : QueryImpl RegistrationRecordPrimitives.Spec m) (pending : registration.ServerInitialSeal) :
    m (RustM (Result registration.ServerRecordAead)) :=
  continueWith pending.request fun request => do
    let reply ← records (.ratchetKdf request)
    pure (pending.resume reply)

def initial (records : QueryImpl RegistrationRecordPrimitives.Spec m) (pending : registration.ServerInitialKdf) :
    m (RustM (Result registration.ServerRecordAead)) :=
  continueWith pending.request fun request => do
    let reply ← records (.initialKdf request)
    continueResult (pending.resume reply) (ratchet records)

variable [LawfulMonad m]

/-- The complete actual ratchet callback factors at the first AEAD capability with no effects dropped on any outcome. -/
theorem ratchet_source (records : QueryImpl RegistrationRecordPrimitives.Spec m)
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (write : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerInitialSeal) :
    RegistrationNativePlatformSourceRecord.fromRatchetWithHash records sealing hash write pending =
      (ratchet records pending >>= fun result => continueResult result
        (RegistrationNativePlatformSourceRecord.fromAeadWithHash sealing hash write)) := by
  unfold RegistrationNativePlatformSourceRecord.fromRatchetWithHash ratchet
  cases requested : pending.request with
  | fail error | div => simp only [continueWith, RegistrationNativePlatformServerRecord.continueWith, pure_bind, continueResult]
  | ok request =>
    simp only [continueWith, RegistrationNativePlatformServerRecord.continueWith, bind_assoc]
    apply bind_congr
    intro reply
    simp only [pure_bind]
    cases outcome : pending.resume reply with
    | fail error | div => rfl
    | ok result => cases result <;> rfl

/-- Both actual KDF callbacks precede the same dynamic source suffix, preserving refusals, panics and divergence without an assumed successful reply. -/
theorem initial_source (records : QueryImpl RegistrationRecordPrimitives.Spec m)
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (write : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerInitialKdf) :
    RegistrationNativePlatformSourceRecord.fromInitialWithHash records sealing hash write pending =
      (initial records pending >>= fun result => continueResult result
        (RegistrationNativePlatformSourceRecord.fromAeadWithHash sealing hash write)) := by
  unfold RegistrationNativePlatformSourceRecord.fromInitialWithHash initial
  cases requested : pending.request with
  | fail error | div => simp only [continueWith, RegistrationNativePlatformServerRecord.continueWith, pure_bind, continueResult]
  | ok request =>
    simp only [continueWith, RegistrationNativePlatformServerRecord.continueWith, bind_assoc]
    apply bind_congr
    intro reply
    cases outcome : pending.resume reply with
    | fail error | div => simp only [continueResult, RegistrationNativePlatformServerRecord.continueResult, pure_bind]
    | ok result => cases result with
      | Err previous => simp only [continueResult, RegistrationNativePlatformServerRecord.continueResult, pure_bind]
      | Ok next => exact ratchet_source records sealing hash write next

def complete {n : Nat} {Encoded : Type}
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (write : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec m)
    (capability : QueryImpl (PqxdhRecordLiftInterface.CapabilitySpec n) m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (control : pqxdh.ServerState) (pending : registration.ServerRecordAead) :
    m (RustM (Result (peer.PublishedPeer Encoded))) := do
  let result ← RegistrationNativePlatformSourceRecord.fromAeadWithHash sealing hash write pending
  RegistrationNativePlatformServerCompletion.continueResult result fun response => do
    let published ← RegistrationNativePlatformServerPublication.program sign encode response
    RegistrationNativePlatformServerCompletion.continueResult published
      (RegistrationNativePlatformServerCompletion.installWith capability control)

/-- Actual response publication and peer insertion follow the same two-KDF cut, retaining every dynamic source callback. -/
theorem completion_source {n : Nat} {Encoded : Type}
    (records : QueryImpl RegistrationRecordPrimitives.Spec m)
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (write : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec m)
    (capability : QueryImpl (PqxdhRecordLiftInterface.CapabilitySpec n) m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (control : pqxdh.ServerState) (pending : registration.ServerInitialKdf) :
    RegistrationNativePlatformSourceCompletion.fromInitialSource records sealing hash write sign capability encode control pending =
      (initial records pending >>= fun result => continueResult result
        (complete sealing hash write sign capability encode control)) := by
  unfold RegistrationNativePlatformSourceCompletion.fromInitialSource
  rw [initial_source, bind_assoc]
  apply bind_congr
  intro prepared
  cases prepared with
  | fail error | div => simp only [continueResult, pure_bind, RegistrationNativePlatformServerCompletion.continueResult]
  | ok result => cases result with
    | Err previous => simp only [continueResult, pure_bind, RegistrationNativePlatformServerCompletion.continueResult]
    | Ok reached => rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.ratchet_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.ratchet_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.completion_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.completion_source
