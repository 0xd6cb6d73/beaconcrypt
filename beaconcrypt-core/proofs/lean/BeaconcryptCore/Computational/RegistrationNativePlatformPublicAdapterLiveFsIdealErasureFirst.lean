-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasurePublish
/-! The same actual successful first opening publishes its derived receive chain and carries that kernel unchanged through byte admission. Hidden first-step material implies a lineage constructor rather than a known chain. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)

/-- The actual optional wrapper keeps the sender id and sequence one beside the same published next-chain kernel. -/
theorem first_finish_some {Plaintext : Type} (send receive next : ChainH) (material : Slot)
    (context : record.OpenFrameContext) (plaintext : Plaintext) :
    InitialOpening.finish (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context)
        (.Some plaintext) =
      .ok (PqxdhServerAuthBeaconFirstOpening.published send next,
        .Some ⟨plaintext, context.sender_kid, 1#u64⟩) := by
  unfold InitialOpening.finish
  rw [(InitialOpening.first_opening_getters send receive next material context).1]
  simp only [bind_tc_ok]
  rw [RawCtxChainReceive.normalFinish_exact, PqxdhServerAuthBeaconFirstOpening.finish_one]
  rfl

/-- Same first-opening publication enters the original complete byte admission with no replacement runtime work. -/
theorem first_completed_some (agreement : agreement.BeaconAgreement) (send receive next : ChainH)
    (material : Slot) (context : record.OpenFrameContext) (plaintext : Slice U8) :
    InitialOpening.completed agreement
        (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) (.Some plaintext) =
      RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen agreement
        ⟨agreement.candidate.server_binding.identity_key_id⟩
        (PqxdhServerAuthBeaconFirstOpening.published send next)
        (.Some ⟨plaintext, context.sender_kid, 1#u64⟩) := by
  unfold InitialOpening.completed
  rw [first_finish_some]
  simp only [pqxdh.BeaconRegistrationCandidate.server_key_id, pqxdh.BeaconAborted.new, bind_tc_ok]
  rfl

/-- A real successful byte admission retains the supplied complete generic kernel exactly. -/
theorem after_open_kernel {K : Type} (agreement : agreement.BeaconAgreement) (rejected : pqxdh.BeaconAborted)
    (kernel : K) (opened : core.option.Option (record.OpenedRecord (Slice U8)))
    (result : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed K)
    (accepted : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen
      agreement rejected kernel opened = .ok (.Ok result)) : result.kernel = kernel := by
  cases opened with
  | none => cases accepted
  | some value =>
    rw [after_open_exact] at accepted
    split at accepted
    · cases accepted
      rfl
    · cases accepted

/-- A real successful first completion retains exactly the same published derived-chain kernel. -/
theorem first_completed_kernel (agreement : agreement.BeaconAgreement) (send receive next : ChainH)
    (material : Slot) (context : record.OpenFrameContext) (plaintext : Slice U8)
    (result : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (accepted : InitialOpening.completed agreement
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) (.Some plaintext) =
        .ok (.Ok result)) : result.kernel = PqxdhServerAuthBeaconFirstOpening.published send next := by
  rw [first_completed_some] at accepted
  exact after_open_kernel _ _ _ _ result accepted

/-- The actual published constructor retains the same Server-to-Beacon receive lineage. -/
theorem published_receive_lineage (send : ChainH) (index : Nat) :
    initialReceiveLineage (PqxdhServerAuthBeaconFirstOpening.published
      (Material := Slot) send (.serverToBeacon, .lineage index)) = true := rfl

/-- A successful first completion with that actual next chain supplies its selected lineage flag internally. -/
theorem first_completed_lineage (agreement : agreement.BeaconAgreement) (send receive : ChainH)
    (index : Nat) (material : Slot) (context : record.OpenFrameContext) (plaintext : Slice U8)
    (result : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (accepted : InitialOpening.completed agreement
      (PqxdhServerAuthBeaconFirstOpening.opening send receive (.serverToBeacon, .lineage index) material context)
      (.Some plaintext) = .ok (.Ok result)) : initialReceiveLineage result.kernel = true := by
  rw [first_completed_kernel agreement send receive _ material context plaintext result accepted]
  exact published_receive_lineage send index

/-- Original chain initialization gives the exact opposite directions for its same returned pair. -/
theorem initial_chains_directions (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reference : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)
    (first second : ChainH)
    (found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH source reference = some (first, second)) :
    first.1 = .serverToBeacon ∧ second.1 = .beaconToServer := by
  cases reference with
  | known chain =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH,
      Option.some.injEq, Prod.mk.injEq] at found
    rcases found with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | root =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH,
      Option.some.injEq, Prod.mk.injEq] at found
    rcases found with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | lineage direction index => cases found

/-- A hidden first-step material cannot come from the known constructor, and its next handle keeps the actual direction and increment. -/
theorem step_hidden_lineage (first : ChainH) (derived : ChainH × Slot)
    (nonce : PqxdhFullSecretInputKdf.NonceOutput)
    (supported : derived ∈ support (step first)) (hidden : derived.2 = .hidden nonce) :
    ∃ direction index, first = (direction, .lineage index) ∧ derived.1 = (direction, .lineage (index + 1)) := by
  rcases first with ⟨direction, chain⟩
  cases chain with
  | known value =>
    unfold step at supported
    obtain ⟨output, _, returned⟩ := OracleComp.mem_support_bind_peel _ _ supported
    simp only [support_pure, Set.mem_singleton_iff] at returned
    subst derived
    cases hidden
  | lineage index =>
    unfold step at supported
    obtain ⟨value, _, returned⟩ := OracleComp.mem_support_bind_peel _ _ supported
    simp only [support_pure, Set.mem_singleton_iff] at returned
    subst derived
    exact ⟨direction, index, rfl, rfl⟩

/-- The same hidden first-step reply and real successful completion supply the selected stored-kernel lineage together. -/
theorem hidden_first_completion_lineage (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reference : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)
    (first second : ChainH)
    (found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH source reference = some (first, second))
    (derived : ChainH × Slot) (nonce : PqxdhFullSecretInputKdf.NonceOutput)
    (supported : derived ∈ support (step first)) (hidden : derived.2 = .hidden nonce)
    (agreement : agreement.BeaconAgreement) (context : record.OpenFrameContext) (plaintext : Slice U8)
    (result : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (accepted : InitialOpening.completed agreement
      (PqxdhServerAuthBeaconFirstOpening.opening second first derived.1 derived.2 context)
      (.Some plaintext) = .ok (.Ok result)) : initialReceiveLineage result.kernel = true := by
  obtain ⟨direction, index, firstEq, nextEq⟩ := step_hidden_lineage first derived nonce supported hidden
  have actualDirection := (initial_chains_directions source reference first second found).1
  rw [firstEq] at actualDirection
  change direction = .serverToBeacon at actualDirection
  subst direction
  rw [nextEq] at accepted
  exact first_completed_lineage agreement second first (index + 1) derived.2 context plaintext result accepted

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_finish_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_finish_some

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_completed_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_completed_some

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_open_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.after_open_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_completed_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_completed_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.published_receive_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.published_receive_lineage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_completed_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_completed_lineage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_chains_directions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_chains_directions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.step_hidden_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.step_hidden_lineage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.hidden_first_completion_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.hidden_first_completion_lineage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.hidden_first_completion_lineage includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.step_hidden_lineage,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_chains_directions,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_completed_lineage]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_completed_some includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_finish_some]
