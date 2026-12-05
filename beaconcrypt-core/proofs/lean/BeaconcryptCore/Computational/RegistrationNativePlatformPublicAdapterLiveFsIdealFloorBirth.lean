-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCreate

/-! Actual Server birth already consumes send cell zero. The literal initializer carries its same born kernel into successful pending output, while the actual schedule preserves the native Server floor through its bookkeeping, root lookup and original first-chain preparation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
open RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending (Pending)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore (Result)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem rust_bind {A B : Type} (work : RustM A) (next : A → RustM B) (result : B)
    (returned : (work >>= next) = ok result) : ∃ value, work = ok value ∧ next value = ok result := by
  cases work with
  | ok value => exact ⟨value, rfl, returned⟩
  | fail error => cases returned
  | div => cases returned

/-- The actual public-service interpretation of successful false birth has a positive sending counter. -/
theorem birth_positive (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (handle : CellService.Handle) (kernel : Kernel) (material : Slot)
    (reached : some (ok kernel, material) ∈ support (simulateQ cellQueries (prepareBirth kdf false handle))) :
    1 ≤ kernel.control.send_sequence.val := by
  cases initial : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf handle with
  | none =>
      simp only [prepareBirth, initial, simulateQ_pure, support_pure, Set.mem_singleton_iff] at reached
      cases reached
  | some chains =>
      rcases chains with ⟨first, second⟩
      simp only [prepareBirth, initial, simulateQ_bind, simulateQ_pure, mem_support_bind_iff] at reached
      obtain ⟨actual, _, returned⟩ := reached
      simp only [support_pure, Set.mem_singleton_iff] at returned
      have paired := Option.some.inj returned
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.post_birth _ _ kernel
        (congrArg Prod.fst paired).symm

/-- A successful literal initializer returns the exact same kernel from its born capability. -/
theorem pending_kernel (initial : RegistrationBoundKeySchedule.PublicInitial) (born : RustM Kernel × Slot)
    (pending : Pending Kernel) (returned : initialPending initial born = ok (.Ok pending)) :
    born.1 = ok pending.kernel := by
  unfold initialPending at returned
  obtain ⟨selected, _, continued⟩ := rust_bind _ _ _ returned
  cases selected with
  | Err control => cases continued
  | Ok prior =>
      obtain ⟨kernel, created, same⟩ := rust_bind _ _ _ continued
      cases RustM.ok.inj same
      exact created

/-- The complete actual Server schedule retains the floor and internally supplies positivity for every successful pending kernel. -/
theorem schedule (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (request : InitialSpec.Domain)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : InitialSpec.Range request × State n source P KemSK)
    (reached : result ∈ support ((serverSchedule kdf request).run before)) :
    ServerFloorH result.2.1.1 ∧ ∀ pending, result.1 = ok (.Ok pending) →
      1 ≤ pending.kernel.control.send_sequence.val := by
  simp only [serverSchedule, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨first, markFirst, second, markSecond, root, got, prepared, born, returned⟩ := reached
  simp only [recordKind, StateT.run, support_pure, Set.mem_singleton_iff] at markFirst
  subst first
  simp only [recordKind, StateT.run, support_pure, Set.mem_singleton_iff] at markSecond
  subst second
  simp only [referenceHandle, StateT.run, support_pure, Set.mem_singleton_iff] at got
  subst root
  simp only [StateT.run_lift] at born
  rw [mem_support_bind_iff] at born
  obtain ⟨actual, called, fromActual⟩ := born
  simp only [support_pure, Set.mem_singleton_iff] at fromActual
  subst prepared
  cases actual with
  | none =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      constructor
      · exact held
      · intro pending successful
        cases successful
  | some value =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      constructor
      · exact held
      · intro pending successful
        have same := pending_kernel request.2 value pending successful
        have paired : value = (ok pending.kernel, value.2) := Prod.ext same rfl
        rw [paired] at called
        exact birth_positive kdf _ pending.kernel value.2 called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.birth_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.birth_positive

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.birth_positive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters.post_birth]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.pending_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.pending_kernel

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.pending_kernel excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.prepareBirth]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.schedule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.schedule

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.schedule includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.birth_positive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.pending_kernel]
