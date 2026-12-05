-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestSchedule
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorldDefinitions
/-! The concrete interim control performs the original honest registration, selected warm-up and one Test. It then reads the current sending chain and the sender's identity, in that order, retaining both replies in the actual chronological history. These program definitions do not claim supported event positivity. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner IdentityOwner)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := control) (KemSK := Unit) PqxdhDeploymentInterface.Mode.P

/-- Source wire position three in both roles names the non-first lineage depth two after each role's actual warm-up. -/
def wirePosition : Direction → U64
  | .serverToBeacon => 3#u64
  | .beaconToServer => 3#u64

/-- The sender is the actual peer or Beacon owner of the completed one-session control. -/
def sender : Direction → RecordOwner
  | .serverToBeacon => .serverPeer 1#u64
  | .beaconToServer => .beacon 0

/-- The identity read names the same role as the current-chain read. -/
def identity : Direction → IdentityOwner
  | .serverToBeacon => .server
  | .beaconToServer => .beacon 0

/-- Both permitted read attempts execute after the original Test, even if a previous reply was refused. -/
noncomputable def postReads (direction : Direction) : OracleComp High Unit := do
  let _ ← (High).query (.inr (.sendChain (sender direction)))
  let _ ← (High).query (.inr (.identity (identity direction)))
  pure ()

/-- The own control retains the original honest registration, original Test and returned ciphertext, then appends the two actual reads. -/
noncomputable def controlAdversary (direction : Direction) (publication : RegistrationNativeExperiment.Public) :
    OracleComp High (Option RawCtxSourceSend.Encrypted) := do
  let answer ← RegistrationNativePlatformPublicAdapterRecordReachabilityTest.controlAdversary
    direction (wirePosition direction) publication
  let _ ← postReads direction
  pure answer

/-- The actual pre-Test counter is two in both roles: Server starts at one and Beacon starts at zero. -/
theorem test_depth : ∀ direction : Direction,
    (match direction with | .serverToBeacon => 1 | .beaconToServer => 0) +
      RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmupCount direction (wirePosition direction) = 2 := by
  decide

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.wirePosition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.wirePosition

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.identity' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.identity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.postReads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.postReads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlAdversary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlAdversary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.test_depth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.test_depth
