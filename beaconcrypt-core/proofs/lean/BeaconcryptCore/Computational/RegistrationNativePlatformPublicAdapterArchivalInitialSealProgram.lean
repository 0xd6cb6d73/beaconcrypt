-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel
/-! Kernel omission preserves the complete original first-record AEAD, commitment and writer program before any interpretation. Every adaptive interpreter therefore retains the same callback effects, poststate and failure behavior. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram
open RegistrationServerRecordExecutor
open RegistrationRecordPrimitives (Spec)
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (Kernel rust)
open RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel (aead commitment write result)
variable {A B Input : Type}

theorem continueWith_map (kernel : Kernel) (action : RustM Input)
    (next : Input → OracleComp Spec (RustM Result)) :
    result kernel <$> continueWith action next =
      continueWith action (fun value => result kernel <$> next value) := by
  cases action <;> rfl

theorem continueResult_map (kernel : Kernel) (change : A → B)
    (action : RustM (core.result.Result A pqxdh.ServerState))
    (next : A → OracleComp Spec (RustM Result)) (replaced : B → OracleComp Spec (RustM Result))
    (compatible : ∀ value, result kernel <$> next value = replaced (change value)) :
    result kernel <$> continueResult action next = continueResult (rust change action) replaced := by
  cases action with
  | fail error | div => simp only [continueResult, rust, map_pure]; rfl
  | ok outcome => cases outcome <;> first | exact compatible _ | simp only [continueResult, rust,
      RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful, map_pure]; rfl

theorem fromWrite (pending : registration.ServerRecordWrite) (kernel : Kernel) :
    RegistrationServerRecordExecutor.fromWrite (write pending kernel) =
      result kernel <$> RegistrationServerRecordExecutor.fromWrite pending := by
  unfold RegistrationServerRecordExecutor.fromWrite
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.write_request]
  symm
  rw [continueWith_map]
  apply congrArg (continueWith pending.request)
  funext request
  rw [map_bind]
  apply bind_congr
  intro reply
  rw [map_pure, RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.write_resume]

theorem fromCommitment (pending : registration.ServerRecordCommitment) (kernel : Kernel) :
    RegistrationServerRecordExecutor.fromCommitment (commitment pending kernel) =
      result kernel <$> RegistrationServerRecordExecutor.fromCommitment pending := by
  unfold RegistrationServerRecordExecutor.fromCommitment
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.commitment_transcript]
  symm
  rw [continueWith_map]
  apply congrArg (continueWith pending.transcript)
  funext transcript
  rw [map_bind]
  apply bind_congr
  intro reply
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.commitment_resume pending kernel reply]
  exact continueResult_map kernel (fun next => write next kernel) (pending.resume reply)
    RegistrationServerRecordExecutor.fromWrite RegistrationServerRecordExecutor.fromWrite
    (fun next => (fromWrite next kernel).symm)

theorem fromAead (pending : registration.ServerRecordAead) (kernel : Kernel) :
    RegistrationServerRecordExecutor.fromAead (aead pending kernel) =
      result kernel <$> RegistrationServerRecordExecutor.fromAead pending := by
  unfold RegistrationServerRecordExecutor.fromAead
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.aead_request]
  symm
  rw [continueWith_map]
  apply congrArg (continueWith pending.request)
  funext request
  rw [map_bind]
  apply bind_congr
  intro reply
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.aead_resume pending kernel reply]
  exact continueResult_map kernel (fun next => commitment next kernel) (pending.resume reply)
    RegistrationServerRecordExecutor.fromCommitment RegistrationServerRecordExecutor.fromCommitment
    (fun next => (fromCommitment next kernel).symm)

theorem interpreted {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl Spec m) (pending : registration.ServerRecordAead) (kernel : Kernel) :
    simulateQ impl (RegistrationServerRecordExecutor.fromAead (aead pending kernel)) =
      result kernel <$> simulateQ impl (RegistrationServerRecordExecutor.fromAead pending) := by
  rw [fromAead, simulateQ_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram.continueWith_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram.continueWith_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram.continueResult_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram.continueResult_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram.fromWrite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram.fromWrite
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram.fromCommitment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram.fromCommitment
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram.fromAead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram.fromAead
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram.interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram.interpreted
