-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlInstall
/-! The actual insertion controller passes its original live-counter gate and transfers the exact published peer through the real vacant-entry capability. Its local allocation and vacancy cuts are explicit until the initialized source prefix discharges them. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlInsert
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix (Local)
variable {n : Nat}
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)

/-- Real insertion and publication return the same owned identifier, successor and bytes, with the exact published kernel installed at the vacant entry. -/
theorem insert (control : pqxdh.ServerState) (published : registration.PublishedServerResponse (alloc.vec.Vec U8))
    (next : pqxdh.server_next_key_id control = .ok (.Ok published.control.last_key_id))
    (before : Local (n := n)) (selected : PqxdhRecordLiftWorld.Server)
    (found : before.world.1.server = some selected)
    (vacant : selected.records.server.peers published.binding.assigned_key_id = none) :
    ∃ after, (RegistrationNativePlatformServerCompletion.installWith
      (RegistrationNativePlatformServerCompletion.capability coins) control published).run before =
        pure (.ok (.Ok ⟨published.control, published.binding.assigned_key_id, published.encoded⟩), after) ∧
      after.world.1.owners = before.world.1.owners ∧ after.world.1.seeds = before.world.1.seeds ∧
      after.world.1.used = before.world.1.used ∧ ∃ current, after.world.1.server = some current ∧
        current.records.server.peers published.binding.assigned_key_id = some
          ⟨(PqxdhRecordLiftInterface.PeerBinding.ofSession published.binding).identity, published.kernel,
            (PqxdhRecordLiftInterface.PeerBinding.ofSession published.binding).associatedArray selected.records.server.identity⟩ := by
  have began : peer.begin_peer_insert control published = .ok (.Ok
      ⟨control, published.control, ⟨published.binding, published.kernel⟩, published.encoded⟩) := by
    simp only [peer.begin_peer_insert, next, registration.PublishedServerResponse.into_parts,
      pqxdh.ServerState.impl.last_key_id, peer.Peer.from_trusted_parts, bind_tc_ok]
    dsimp! only
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  unfold RegistrationNativePlatformServerCompletion.installWith
  rw [began]
  simp only [RegistrationNativePlatformServerCompletion.continueResult, PeerOwnership.peer_insert_request,
    PeerOwnership.peer_insert_parts, RegistrationNativePlatformServerCompletion.continueWith, StateT.run_bind]
  obtain ⟨after, installed, owners, seeds, used, current, existsCurrent, peer⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlInstall.server published.binding.assigned_key_id
      (PqxdhRecordLiftInterface.PeerBinding.ofSession published.binding) published.kernel before selected found vacant
  rw [installed]
  simp only [pure_bind, StateT.run_pure, PeerOwnership.publication_finish, ite_true]
  exact ⟨after, rfl, owners, seeds, used, current, existsCurrent, peer⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlInsert
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlInsert.insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlInsert.insert
