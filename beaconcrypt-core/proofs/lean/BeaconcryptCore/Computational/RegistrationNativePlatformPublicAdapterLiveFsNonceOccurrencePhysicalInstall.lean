-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePhysicalAdaptive

/-! Actual Server and Beacon installation adds at most the supplied kernel's sender allowance. Original missing/vacant/initSent/refusal guards, administrative updates, optional outcomes and full reached Native masks remain actual. This local birth-payment layer introduces no caller vacancy/frame or lifetime certificate; root/token/phase credit must be supplied by the actual controller internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhRecordLiftInterface
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private noncomputable instance installU64Fintype : Fintype Std.U64 := by
  classical
  exact Fintype.ofInjective (fun value : Std.U64 => value.bv) (by
    intro left right same
    cases left
    cases right
    cases same
    rfl)

private theorem peer_allowance_replace_le {Metadata : Type} (direction : Direction) (ordinal : Nat)
    (before : Std.U64 → Option (RawCtxGenericRoleStorage.Peer Kernel Metadata))
    (index : Std.U64) (next : Option (RawCtxGenericRoleStorage.Peer Kernel Metadata)) :
    (∑ keyId : Std.U64, peerAllowance direction ordinal (Function.update before index next keyId)) ≤
      (∑ keyId : Std.U64, peerAllowance direction ordinal (before keyId)) + peerAllowance direction ordinal next := by
  classical
  have old := Finset.sum_erase_add (Finset.univ : Finset Std.U64)
    (fun keyId => peerAllowance direction ordinal (before keyId)) (Finset.mem_univ index)
  have updated := Finset.sum_erase_add (Finset.univ : Finset Std.U64)
    (fun keyId => peerAllowance direction ordinal (Function.update before index next keyId)) (Finset.mem_univ index)
  have others : (∑ keyId ∈ (Finset.univ : Finset Std.U64).erase index,
      peerAllowance direction ordinal (Function.update before index next keyId)) =
      ∑ keyId ∈ (Finset.univ : Finset Std.U64).erase index, peerAllowance direction ordinal (before keyId) := by
    apply Finset.sum_congr rfl
    intro keyId present
    rw [Function.update_of_ne (Finset.mem_erase.mp present).1]
  rw [others, Function.update_self] at updated
  omega

private theorem list_allowance_replace_le {A : Type} (value : A → Nat)
    (before : List A) (index : Nat) (next : A) :
    ((before.set index next).map value).sum ≤ (before.map value).sum + value next := by
  induction before generalizing index with
  | nil => simp only [List.set_nil, List.map_nil, List.sum_nil]; exact Nat.zero_le _
  | cons head tail ih =>
    cases index with
    | zero => simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
    | succ index =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      have rest := ih index
      omega

/-- The actual vacant-peer Server installation can add only the SAME supplied kernel's allowance. -/
theorem install_server_allowance (direction : Direction) (ordinal : Nat)
    (keyId : U64) (binding : PeerBinding) (kernel : Kernel) (before : RecordState n) :
    recordAllowance direction ordinal (installServerKernel keyId binding kernel before).2 ≤
      recordAllowance direction ordinal before + sendPotential direction ordinal kernel.send_chain := by
  cases found : before.server with
  | none =>
    simp only [installServerKernel, chargeKind, found, recordAllowance, serverAllowance]
    omega
  | some server =>
    cases peer : server.records.server.peers keyId with
    | none =>
      simp only [installServerKernel, chargeKind, found, peer, Option.isNone_none, ite_true, recordAllowance]
      have inserted := peer_allowance_replace_le direction ordinal server.records.server.peers keyId
        (some ⟨binding.identity, kernel, binding.associatedArray server.records.server.identity⟩)
      change (∑ kid : Std.U64, peerAllowance direction ordinal (Function.update server.records.server.peers keyId
        (some ⟨binding.identity, kernel, binding.associatedArray server.records.server.identity⟩) kid)) +
          (before.owners.map (phaseAllowance direction ordinal)).sum ≤
        (∑ kid : Std.U64, peerAllowance direction ordinal (server.records.server.peers kid)) +
          (before.owners.map (phaseAllowance direction ordinal)).sum + sendPotential direction ordinal kernel.send_chain
      change (∑ kid : Std.U64, peerAllowance direction ordinal (Function.update server.records.server.peers keyId
        (some ⟨binding.identity, kernel, binding.associatedArray server.records.server.identity⟩) kid)) ≤
        (∑ kid : Std.U64, peerAllowance direction ordinal (server.records.server.peers kid)) +
          sendPotential direction ordinal kernel.send_chain at inserted
      omega
    | some existing =>
      simp only [installServerKernel, chargeKind, found, peer, Option.isNone_some, recordAllowance]
      exact Nat.le_add_right _ _

/-- The actual initSent-only Beacon installation can add only the SAME supplied kernel's allowance. -/
theorem install_beacon_allowance (direction : Direction) (ordinal : Nat)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel) (before : RecordState n) :
    recordAllowance direction ordinal (installBeaconKernel owner shell kernel before).2 ≤
      recordAllowance direction ordinal before + sendPotential direction ordinal kernel.send_chain := by
  unfold installBeaconKernel
  dsimp only
  split
  · have replaced := list_allowance_replace_le (phaseAllowance direction ordinal) before.owners owner (.established shell kernel)
    simp only [chargeKind, recordAllowance]
    change ((before.owners.set owner (.established shell kernel)).map (phaseAllowance direction ordinal)).sum ≤
      (before.owners.map (phaseAllowance direction ordinal)).sum + sendPotential direction ordinal kernel.send_chain at replaced
    omega
  · change recordAllowance direction ordinal (chargeKind .administrative before) ≤ _
    exact Nat.le_add_right _ _

private theorem compiled_server_install_run
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (keyId : U64) (binding : PeerBinding) (kernel : Kernel) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((installKernelWord keyId binding kernel).run before))).run counter) =
    pure (((installServerKernel keyId binding kernel before.1.1.server.world.world).1,
      replaceRecord (installServerKernel keyId binding kernel before.1.1.server.world.world).2 before), counter) := by
  simp only [installKernelWord, worldWork, nativeWork, StateT.run, map_pure, simulateQ_pure]
  rfl

private theorem compiled_beacon_install_run
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.BeaconFinish.beaconInstallWord owner shell kernel).run before))).run counter) =
    pure (((installBeaconKernel owner shell kernel before.1.1.server.world.world).1,
      ((maskNative (replaceRecord (installBeaconKernel owner shell kernel before.1.1.server.world.world).2 before).1.1,
        before.1.2), before.2)), counter) := by
  simp only [Component.BeaconFinish.beaconInstallWord, StateT.run, simulateQ_pure]
  rfl

/-- Actual Server installation issues no selected seal; its administrative state update remains intact. -/
theorem compiled_server_install_zero
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (keyId : U64) (binding : PeerBinding) (kernel : Kernel) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((installKernelWord keyId binding kernel).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  rw [compiled_server_install_run]
  exact isQueryBoundP_pure _ _ _

/-- The SAME actual Server installation result adds at most its supplied kernel's potential. -/
theorem compiled_server_install_allowance
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (keyId : U64) (binding : PeerBinding) (kernel : Kernel) (before : State n source P KemSK) (counter : Nat)
    (result : (Bool × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((installKernelWord keyId binding kernel).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + sendPotential direction ordinal kernel.send_chain := by
  rw [compiled_server_install_run, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact install_server_allowance direction ordinal keyId binding kernel before.1.1.server.world.world

/-- Actual Beacon installation issues no selected seal, including every readiness refusal and mask. -/
theorem compiled_beacon_install_zero
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.BeaconFinish.beaconInstallWord owner shell kernel).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  rw [compiled_beacon_install_run]
  exact isQueryBoundP_pure _ _ _

/-- The SAME actual Beacon installation result adds at most its supplied kernel's potential. -/
theorem compiled_beacon_install_allowance
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (owner : Nat) (shell : BeaconShell) (kernel : Kernel) (before : State n source P KemSK) (counter : Nat)
    (result : (Bool × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((Component.BeaconFinish.beaconInstallWord owner shell kernel).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + sendPotential direction ordinal kernel.send_chain := by
  rw [compiled_beacon_install_run, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact install_beacon_allowance direction ordinal owner shell kernel before.1.1.server.world.world

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.install_server_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.install_server_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.install_beacon_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.install_beacon_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_install_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_install_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_install_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_install_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_install_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_install_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_install_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_install_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.install_server_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.peerAllowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.install_beacon_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseAllowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_install_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installServerKernel]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_install_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.install_server_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_install_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installBeaconKernel]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_install_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.install_beacon_allowance]
