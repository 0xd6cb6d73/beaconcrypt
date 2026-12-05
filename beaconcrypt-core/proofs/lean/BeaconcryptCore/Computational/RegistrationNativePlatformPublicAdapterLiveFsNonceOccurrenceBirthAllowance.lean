-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePhysicalInstall

/-! The SAME evaluated birth result pays its original initial Server seal and its role-specific sender kernel from one directional root credit. Known and lineage handles add no hidden allowance. Actual installation consumes that supplied kernel with every refusal/mask retained; actual token/phase single-use and complete controller composition remain internal obligations. -/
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
open RawCtxSelectedMessageKey (Slot)
open PqxdhRecordLiftInterface
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The selected root gives each direction only its actual sending role; other handles give no credit. -/
def birthRoleCredit (direction : Direction) (beacon : Bool) : CellService.Handle → Nat
  | .root => if direction = (if beacon then .beaconToServer else .serverToBeacon) then 1 else 0
  | _ => 0

/-- Only a hidden initial Server sealing material spends one selected query; Beacon opening spends zero. -/
def birthInitialCharge : Bool → Slot → Nat
  | true, _ => 0
  | false, .hidden _ => 1
  | false, .known _ => 0

/-- The SAME actual birth material and successful kernel pay the initial seal plus remaining sender allowance exactly. -/
theorem evaluated_birth_role_allowance
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (beacon : Bool)
    (rootHandle : CellService.Handle) (kernel : Kernel) (material : Slot)
    (supported : some (RustM.ok kernel, material) ∈ support (simulateQ (evaluateCells crypto world stop direction ordinal)
      (simulateQ cellQueries (prepareBirth crypto beacon rootHandle)))) :
    birthInitialCharge beacon material +
      sendPotential direction ordinal kernel.send_chain = birthRoleCredit direction beacon rootHandle := by
  cases rootHandle with
  | root =>
    rw [evaluated_birth_root_run] at supported
    simp only [support_pure, Set.mem_singleton_iff] at supported
    have fields := post_birth_kernel_fields beacon _ _ kernel
      (congrArg Prod.fst (Option.some.inj supported)).symm
    have materialSame : material = slotAt crypto world direction ordinal .serverToBeacon 0 :=
      congrArg Prod.snd (Option.some.inj supported)
    rw [fields.1, materialSame]
    cases beacon <;> cases direction <;> cases ordinal <;>
      simp [birthRoleCredit, birthInitialCharge, sendPotential, slotAt, RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slotAt]
  | lineage lineage index =>
    have original := evaluated_birth_full_support crypto world stop direction ordinal beacon (.lineage lineage index) _ supported
    rw [birth_lineage_run] at original
    simp only [support_pure, Set.mem_singleton_iff] at original
    cases original
  | known chain =>
    have original := evaluated_birth_full_support crypto world stop direction ordinal beacon (.known chain) _ supported
    obtain ⟨value, known⟩ := (birth_known_kernel_chains crypto beacon chain kernel material original).1
    have sender : kernel.send_chain = (kernel.send_chain.1, .known value) := Prod.ext rfl known
    rcases birth_nonroot_material crypto beacon (.known chain) (by intro impossible; cases impossible)
        (some (.ok kernel, material)) original with impossible | ⟨born, actual, same⟩
    · cases impossible
    · have materialSame : material = .known actual := congrArg Prod.snd (Option.some.inj same)
      rw [sender, materialSame]
      cases beacon <;> rfl

/-- Actual Server installation of the SAME born kernel and first seal share only the Server-direction root credit. -/
theorem installed_server_birth_allowance
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootHandle : CellService.Handle) (kernel : Kernel) (material : Slot)
    (born : some (RustM.ok kernel, material) ∈ support (simulateQ (evaluateCells crypto world stop direction ordinal)
      (simulateQ cellQueries (prepareBirth crypto false rootHandle))))
    (keyId : U64) (binding : PeerBinding) (before : State n source P KemSK) (counter : Nat)
    (result : (Bool × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells crypto world stop direction ordinal)
      ((installKernelWord keyId binding kernel).run before))).run counter)) :
    birthInitialCharge false material +
      recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + birthRoleCredit direction false rootHandle := by
  have credit := evaluated_birth_role_allowance crypto world stop direction ordinal false rootHandle kernel material born
  have installed := compiled_server_install_allowance crypto world stop direction ordinal keyId binding kernel before counter result supported
  change birthInitialCharge false material + sendPotential direction ordinal kernel.send_chain =
    birthRoleCredit direction false rootHandle at credit
  omega

/-- Actual Beacon installation of the SAME born kernel spends only the Beacon-direction root credit; opening adds no seal. -/
theorem installed_beacon_birth_allowance
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootHandle : CellService.Handle) (kernel : Kernel) (material : Slot)
    (born : some (RustM.ok kernel, material) ∈ support (simulateQ (evaluateCells crypto world stop direction ordinal)
      (simulateQ cellQueries (prepareBirth crypto true rootHandle))))
    (owner : Nat) (shell : BeaconShell) (before : State n source P KemSK) (counter : Nat)
    (result : (Bool × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells crypto world stop direction ordinal)
      ((Component.BeaconFinish.beaconInstallWord owner shell kernel).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world + birthRoleCredit direction true rootHandle := by
  have credit := evaluated_birth_role_allowance crypto world stop direction ordinal true rootHandle kernel material born
  have installed := compiled_beacon_install_allowance crypto world stop direction ordinal owner shell kernel before counter result supported
  simp only [birthInitialCharge, Nat.zero_add] at credit
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birthRoleCredit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birthRoleCredit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birthInitialCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birthInitialCharge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_role_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_role_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installed_server_birth_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installed_server_birth_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installed_beacon_birth_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installed_beacon_birth_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birthRoleCredit excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birthInitialCharge excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_role_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.post_birth_kernel_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installed_server_birth_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_install_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.installed_beacon_birth_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_beacon_install_allowance]
