-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRoutes
/-! Literal current control World sends retain their actual complete World, native/platform and attempted-frame state. Established lookup and counter facts are local source-state cuts to be discharged by initialized Build/Finish, not assumed security or whole-profile correspondence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWorld
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame)
variable {n : Nat} {Reader Response : Type}
abbrev Peer := RawCtxServerRouting.Peer RegistrationNativePlatformPublicAdapterLiveDisclosureControlRoutes.AD

/-- The actual dynamic Server World step publishes, advances the selected stored peer and retains all Beacon/seed fields. -/
theorem server (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (plaintext : Pqxdh.Bytes)
    (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20) (kid : U64)
    (before : PqxdhRecordLiftWorld.State n) (selectedServer : PqxdhRecordLiftWorld.Server)
    (selected : before.server = some selectedServer) (peer : Peer) (found : selectedServer.records.server.peers kid = some peer)
    (available : peer.kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (previous : Unit)
    (result : (Option RawCtxSourceSend.Encrypted × PqxdhRecordLiftWorld.State n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformOrdinaryWorld.serverStep (setup hmac) codec reserveFrame route
      (.inl (plaintext, kid))).run before).run previous)) :
    ∃ message currentServer currentPeer, result.1.1 = some message ∧ result.1.2.server = some currentServer ∧
      currentServer.records.server.peers kid = some currentPeer ∧
      currentPeer.kernel.refined.control.send_sequence.val = peer.kernel.refined.control.send_sequence.val + 1 ∧
      currentPeer.metadata = peer.metadata ∧ result.1.2.owners = before.owners ∧
      result.1.2.seeds = before.seeds ∧ result.1.2.used = before.used := by
  simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, StateT.run, selected] at supported
  change result ∈ support ((do
    let performed ← ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame)
      (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes
        (fun _ => selectedServer.sender) route codec.frameRead (.inl (plaintext, kid))).run selectedServer.records))).run before.primitive).run previous
    pure ((performed.1.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.serverTag (.inl (plaintext, kid))) performed.1.1.2
      {before with server := some {selectedServer with records := performed.1.1.1.2}, primitive := performed.1.2}), performed.2)) : ProbComp _) at supported
  simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨performed, called, same⟩ := supported
  cases same
  have actual : (performed.1.1, (performed.1.2, performed.2)) ∈ support
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame).flattenStateT
        (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes
          (fun _ => selectedServer.sender) route codec.frameRead (.inl (plaintext, kid))).run selectedServer.records))).run
            (before.primitive, previous)) := by
    rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
    exact ⟨performed, called, rfl⟩
  obtain ⟨message, current, returned, stored, sequence, _identity, metadata, _raw⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRoutes.server hmac codec (fun _ => selectedServer.sender)
      route codec.frameRead plaintext nonempty small kid selectedServer.records peer found available
      (before.primitive, previous) (performed.1.1, (performed.1.2, performed.2)) actual
  exact ⟨message, {selectedServer with records := performed.1.1.1.2}, current, returned, rfl, stored,
    sequence, metadata, rfl, rfl, rfl⟩

/-- The actual established Beacon World step advances the same owner and retains the Server and seed fields. -/
theorem beacon (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (plaintext : Pqxdh.Bytes) (nonempty : plaintext.isEmpty = false) (small : plaintext.length ≤ 20)
    (owner : Nat) (before : PqxdhRecordLiftWorld.State n)
    (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ConcreteRatchetKernel)
    (selected : before.owners[owner]? = some (.established shell kernel))
    (available : kernel.refined.control.send_sequence ≠ core.num.U64.MAX) (previous : Unit)
    (result : (Option RawCtxSourceSend.Encrypted × PqxdhRecordLiftWorld.State n) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformOrdinaryWorld.beaconStep (setup hmac) codec reserveFrame owner
      (.inl plaintext)).run before).run previous)) :
    ∃ message current, result.1.1 = some message ∧ result.1.2.owners[owner]? = some (.established shell current) ∧
      current.refined.control.send_sequence.val = kernel.refined.control.send_sequence.val + 1 ∧
      result.1.2.ownerRaw owner = before.ownerRaw owner ∧ result.1.2.server = before.server ∧
      result.1.2.seeds = before.seeds ∧ result.1.2.used = before.used := by
  simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, StateT.run, selected] at supported
  change result ∈ support ((do
    let performed ← ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame)
      (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler codec.frameRead (.inl plaintext)).run
        ⟨.established shell kernel, before.ownerRaw owner⟩))).run before.primitive).run previous
    pure ((performed.1.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.beaconTag owner) performed.1.1.2
      { before with
          owners := before.owners.set owner performed.1.1.1.2.phase
          ownerRaw := Function.update before.ownerRaw owner performed.1.1.1.2.rawAttempts
          primitive := performed.1.2 }), performed.2)) : ProbComp _) at supported
  simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨performed, called, same⟩ := supported
  cases same
  have actual : (performed.1.1, (performed.1.2, performed.2)) ∈ support
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives (setup hmac) codec reserveFrame).flattenStateT
        (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler codec.frameRead (.inl plaintext)).run
          ⟨.established shell kernel, before.ownerRaw owner⟩))).run (before.primitive, previous)) := by
    rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
    exact ⟨performed, called, rfl⟩
  obtain ⟨message, current, returned, phase, sequence, raw⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRoutes.beacon hmac codec codec.frameRead plaintext
      nonempty small shell kernel (before.ownerRaw owner) available (before.primitive, previous)
      (performed.1.1, (performed.1.2, performed.2)) actual
  refine ⟨message, current, returned, ?_, sequence, ?_, rfl, rfl, rfl⟩
  · change (before.owners.set owner performed.1.1.1.2.phase)[owner]? = some (.established shell current)
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1, phase]
  · change Function.update before.ownerRaw owner performed.1.1.1.2.rawAttempts owner = before.ownerRaw owner
    rw [Function.update_self, raw]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWorld
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWorld.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWorld.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWorld.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlWorld.beacon
