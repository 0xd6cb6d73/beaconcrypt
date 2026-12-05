-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac
/-! Exact field order for the shared control cell: initial chains are its left/right coordinates; ordinary message keys use left, next chains use right, and nonces use the final 12 bytes. These source projection laws introduce no independent initial-cell table or security assumption. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac

theorem full_bytes (cell : Cell) :
    (joinBlocks (firstBlock cell) zeroSalt).toList = cell.left.toList ++ cell.right.toList ++ List.replicate 12 0 := by
  change (cell.left.toList ++ cell.right.toList) ++ (List.replicate 64 (0 : UInt8)).take 12 = _
  simp

theorem initial_projection (cell : Cell) :
    PqxdhJointKdf.initialProjection (joinBlocks (firstBlock cell) zeroSalt) = (cell.left.toList, cell.right.toList) := by
  unfold PqxdhJointKdf.initialProjection PqxdhJointKdf.first32 PqxdhJointKdf.second32 PqxdhJointKdf.streamBytes
  rw [full_bytes]
  simp

/-- Both initial directional seeds are the same source cell's first two coordinates. -/
theorem initial (table : RootOutput → Option Cell) (rootInput : Pqxdh.Bytes)
    (shape : rootInput.length = 192) (root parent : RootOutput) (cell : Cell)
    (found : table parent = some cell) :
    Pqxdh.rootChains (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto
      (hmac table rootInput root)) parent.toList = (cell.left.toList, cell.right.toList) := by
  rw [source_initial table rootInput shape root parent cell found, initial_projection]

/-- The actual ordinary next chain is the second coordinate of that same complete source expansion. -/
theorem next (table : RootOutput → Option Cell) (rootInput : Pqxdh.Bytes)
    (shape : rootInput.length = 192) (root parent : RootOutput) (cell : Cell)
    (found : table parent = some cell) :
    Pqxdh.nextChain (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto
      (hmac table rootInput root)) parent.toList = cell.right.toList := by
  unfold Pqxdh.nextChain
  rw [source_step table rootInput shape root parent cell found, full_bytes]
  simp

/-- The original record key and nonce retain their actual first32/final12 field order. -/
theorem material (table : RootOutput → Option Cell) (rootInput : Pqxdh.Bytes)
    (shape : rootInput.length = 192) (root parent : RootOutput) (cell : Cell)
    (found : table parent = some cell) :
    Pqxdh.msgMaterial (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto
      (hmac table rootInput root)) parent.toList = (cell.left.toList, List.replicate 12 0) := by
  unfold Pqxdh.msgMaterial
  rw [source_step table rootInput shape root parent cell found, full_bytes]
  simp [List.drop_append]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.full_bytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.full_bytes
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.initial_projection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.initial_projection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.initial
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.next
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.material
