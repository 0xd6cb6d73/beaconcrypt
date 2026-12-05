-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRegisteredTest
/-! The actual stored sender determines the original Test snapshot depth through its public H route. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
variable {n : Nat}

/-- The actual public sender route selects the SAME stored kernel, counter and lineage, including the local Beacon's physical owner index. -/
theorem sender_kernel_at (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (depth : Nat) (before : StateH n source Unit Unit) (started : SenderAt direction depth before) :
    ∃ kernel : KernelH,
      kernelH (sender direction) (maskNativeH before.1.1) = some kernel ∧
      kernel.control.send_sequence.val = depth ∧ kernel.send_chain = (direction, .lineage depth) := by
  cases direction with
  | serverToBeacon =>
      obtain ⟨server, peer, stored, found, counter, chain⟩ := started
      refine ⟨peer.kernel, ?_, counter, chain⟩
      change ((serverStoreH before).bind fun current => (current.records.server.peers 1#u64).map (·.kernel)) = some peer.kernel
      rw [stored]
      simp only [Option.bind_some, found, Option.map_some]
  | beaconToServer =>
      obtain ⟨owner, shell, kernel, found, physical, counter, chain⟩ := started
      refine ⟨kernel, ?_, counter, chain⟩
      change kernelH (.beacon 0) before.1.1 = some kernel
      simp only [kernelH, found, Option.bind_some, physical]

/-- The original view depth is the actual selected stored counter at the same masked H entrance. -/
theorem sender_view_depth (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (depth : Nat) (before : StateH n source Unit Unit) (started : SenderAt direction depth before)
    (left right : Slice U8) (position : Nat) :
    let scope : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope :=
      ⟨RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction, left, right, position⟩
    (viewH (maskNativeH before.1.1)).depth scope = some depth := by
  obtain ⟨kernel, found, counter, chain⟩ := sender_kernel_at direction depth before started
  have owner : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction) = sender direction := by
    cases direction <;> rfl
  change (kernelH _ (maskNativeH before.1.1)).map (fun value => value.control.send_sequence.val) = some depth
  rw [owner, found]
  exact congrArg some counter

/-- The SAME actual Test snapshot is at depth two and retains its original incoming scope, private root lookup and local public roster. -/
theorem test_snapshot_at_two (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (value : Fin 2) (reply : Option RawCtxSourceSend.Encrypted)
    (before : StateH n source Unit Unit) (client : StateG CellService.Handle source Unit)
    (started : SenderAt direction 2 before) :
    let scope : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope :=
      ⟨RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction,
        RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice,
        RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice,
        client.ledger.transcript.length + client.history.observations.length⟩
    (testAfterH direction value reply before client).snapshots =
      client.snapshots ++ [⟨scope, some 2,
        client.roots (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner scope.handle),
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster before.1.1.beacons⟩] := by
  dsimp only
  rw [test_after_snapshot]
  have depth := sender_view_depth direction 2 (coinAfterH before)
    ((coin_after_sender_at direction 2 before).mpr started)
    RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testLeftSlice
    RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testRightSlice
    (client.ledger.transcript.length + client.history.observations.length)
  rw [depth]
  rfl

/-- The actual post-Test sender's current sending chain is the later depth-three lineage at that same public route. -/
theorem test_sender_chain (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (before : StateH n source Unit Unit) (started : SenderAt direction 3 before) :
    (kernelH (sender direction) (maskNativeH before.1.1)).map (·.send_chain) =
      some (direction, .lineage 3) := by
  obtain ⟨kernel, found, counter, chain⟩ := sender_kernel_at direction 3 before started
  rw [found]
  exact congrArg some chain

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sender_kernel_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sender_kernel_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sender_view_depth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sender_view_depth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.test_snapshot_at_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.test_snapshot_at_two

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.test_sender_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.test_sender_chain
