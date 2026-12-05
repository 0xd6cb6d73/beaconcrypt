-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsBuildPublication

/-! Actual first-record/publication and Server schedule compose on the same complete reached Word. Every real optional/Rust outcome and original marker is retained; plaintext bounds come from the literal allocated slice. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

private theorem body_bind_apply {A B S : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let reached ← work before; next reached.1 reached.2) := rfl

/-- The same actual first-record client and publication suffix use at most two hashes and one selected seal. -/
theorem build_from_initial_class (kind : QueryClass) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK) :
    ((Completion.fromInitial decode allocation recordWriter credential writer control value).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 2 | .seal => 1 | .raw => 0) := by
  unfold Completion.fromInitial
  simp only [StateT.run_bind]
  have joined := isQueryBoundP_bind (build_initial_class decode allocation recordWriter value kind before)
    (fun actual _supported => build_after_record_class kind credential writer control actual.1 actual.2)
  cases kind <;> exact joined

/-- The only selected sealing plaintext in the body is the actual structurally bounded first-record plaintext. -/
theorem build_from_initial_fits (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK) :
    ((Completion.fromInitial decode allocation recordWriter credential writer control value).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  unfold Completion.fromInitial
  simp only [StateT.run_bind]
  apply allQueriesSatisfy_bind (build_initial_fits decode allocation recordWriter value before)
  intro actual
  exact no_seals_plaintext_fits _ _ (build_after_record_class .seal credential writer control actual.1 actual.2)

/-- Original initial/ratchet markers, reference lookup and first-chain preparation consume no CTX class. -/
theorem build_schedule_class (kind : QueryClass) (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : InitialSpec.Domain) (before : State n source P KemSK) :
    ((serverSchedule crypto request).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  simp only [serverSchedule, recordKind, referenceHandle, StateT.run, body_bind_apply, pure_bind]
  simp only [StateT.lift]
  refine isQueryBoundP_bind (n := 0) (m := 0) ?_ ?_
  · refine isQueryBoundP_bind (n := 0) (m := 0) (cells_service_bound kind _) ?_
    intro born _supported
    exact isQueryBoundP_pure _ _ _
  · intro actual _supported
    rcases actual with ⟨born, reached⟩
    cases born <;> exact isQueryBoundP_pure _ _ _

/-- The actual full scheduled body retains all reached state and refused outcomes at the same two-hash/one-seal allowance. -/
theorem build_service_class (kind : QueryClass) (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK) :
    ((Build.service crypto decode allocation recordWriter credential writer control reference initial).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 2 | .seal => 1 | .raw => 0) := by
  unfold Build.service
  simp only [StateT.run_bind]
  rw [← Nat.zero_add (match kind with | .hash => 2 | .seal => 1 | .raw => 0)]
  refine isQueryBoundP_bind (build_schedule_class kind crypto _ before) ?_
  intro actual _supported
  cases actual.1 with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok result => cases result with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok value => exact build_from_initial_class kind decode allocation recordWriter credential writer control value actual.2

/-- Every selected plaintext in the literal scheduled body satisfies the public slice bound internally. -/
theorem build_service_fits (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK) :
    ((Build.service crypto decode allocation recordWriter credential writer control reference initial).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  unfold Build.service
  simp only [StateT.run_bind]
  apply allQueriesSatisfy_bind (no_seals_plaintext_fits _ _ (build_schedule_class .seal crypto _ before))
  intro actual
  cases actual.1 with
  | fail error => trivial
  | div => trivial
  | ok result => cases result with
    | Err previous => trivial
    | Ok value => exact build_from_initial_fits decode allocation recordWriter credential writer control value actual.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_from_initial_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_from_initial_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_from_initial_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_from_initial_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_schedule_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_schedule_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_service_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_service_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_service_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_service_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_from_initial_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_initial_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_after_record_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_service_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_schedule_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_from_initial_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_service_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_from_initial_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.no_seals_plaintext_fits]
