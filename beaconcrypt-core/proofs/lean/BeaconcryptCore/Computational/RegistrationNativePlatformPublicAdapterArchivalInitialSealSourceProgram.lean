-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceRecord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel
/-! The actual adapter seal, mutable commitment hash and writer callbacks retain their enclosing RustM failures and divergence. Replacing the unread advanced kernel changes only a successful final response, including under a shared stateful implementation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourceProgram
open RegistrationServerRecordExecutor (Result)
open RegistrationNativePlatformServerRecord (continueWith continueResult)
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (Kernel rust)
open RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel (aead commitment write result)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
variable {A B Input : Type}

private theorem continueWith_map (kernel : Kernel) (action : RustM Input)
    (next : Input → m (RustM Result)) :
    result kernel <$> continueWith action next =
      continueWith action (fun value => result kernel <$> next value) := by
  cases action <;> simp only [continueWith, map_pure] <;> rfl

private theorem continueResult_map (kernel : Kernel) (change : A → B)
    (action : RustM (core.result.Result A pqxdh.ServerState))
    (next : A → m (RustM Result)) (replaced : B → m (RustM Result))
    (compatible : ∀ value, result kernel <$> next value = replaced (change value)) :
    result kernel <$> continueResult action next = continueResult (rust change action) replaced := by
  cases action with
  | fail error | div => simp only [continueResult, rust, map_pure]; rfl
  | ok outcome => cases outcome <;> first | exact compatible _ | simp only [continueResult, rust,
      RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful, map_pure]; rfl

theorem fromWrite
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordWrite) (kernel : Kernel) :
    RegistrationNativePlatformServerRecord.fromWrite writer (write pending kernel) =
      result kernel <$> RegistrationNativePlatformServerRecord.fromWrite writer pending := by
  unfold RegistrationNativePlatformServerRecord.fromWrite
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.write_request]
  symm
  rw [continueWith_map]
  apply congrArg (continueWith pending.request)
  funext request
  rw [map_bind]
  apply bind_congr
  intro outcome
  rw [map_pure]
  cases outcome with
  | fail error | div => rfl
  | ok reply =>
      exact congrArg pure (RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.write_resume pending kernel reply).symm

theorem fromCommitment
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordCommitment) (kernel : Kernel) :
    RegistrationNativePlatformCommitment.fromCommitment hash writer (commitment pending kernel) =
      result kernel <$> RegistrationNativePlatformCommitment.fromCommitment hash writer pending := by
  rw [RegistrationNativePlatformCommitment.normalize, RegistrationNativePlatformCommitment.normalize]
  symm
  rw [map_bind]
  apply bind_congr
  intro outcome
  have resumed : (do let pair ← outcome; (commitment pending kernel).resume pair.1) =
      rust (fun next => write next kernel) (do let pair ← outcome; pending.resume pair.1) := by
    cases outcome with
    | fail error | div => rfl
    | ok pair => exact RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.commitment_resume pending kernel pair.1
  rw [resumed]
  exact continueResult_map kernel (fun next => write next kernel)
    (do let pair ← outcome; pending.resume pair.1)
    (RegistrationNativePlatformServerRecord.fromWrite writer)
    (RegistrationNativePlatformServerRecord.fromWrite writer)
    (fun next => (fromWrite writer next kernel).symm)

theorem fromAeadWithHash
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (kernel : Kernel) :
    RegistrationNativePlatformSourceRecord.fromAeadWithHash sealing hash writer (aead pending kernel) =
      result kernel <$> RegistrationNativePlatformSourceRecord.fromAeadWithHash sealing hash writer pending := by
  unfold RegistrationNativePlatformSourceRecord.fromAeadWithHash
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.aead_request]
  symm
  rw [continueWith_map]
  apply congrArg (continueWith pending.request)
  funext request
  rw [map_bind]
  apply bind_congr
  intro outcome
  have resumed : (do let reply ← outcome; (aead pending kernel).resume reply) =
      rust (fun next => commitment next kernel) (do let reply ← outcome; pending.resume reply) := by
    cases outcome with
    | fail error | div => rfl
    | ok reply => exact RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.aead_resume pending kernel reply
  rw [resumed]
  exact continueResult_map kernel (fun next => commitment next kernel)
    (do let reply ← outcome; pending.resume reply)
    (RegistrationNativePlatformCommitment.fromCommitment hash writer)
    (RegistrationNativePlatformCommitment.fromCommitment hash writer)
    (fun next => (fromCommitment hash writer next kernel).symm)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourceProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourceProgram.fromWrite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourceProgram.fromWrite

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourceProgram.fromCommitment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourceProgram.fromCommitment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourceProgram.fromAeadWithHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourceProgram.fromAeadWithHash
