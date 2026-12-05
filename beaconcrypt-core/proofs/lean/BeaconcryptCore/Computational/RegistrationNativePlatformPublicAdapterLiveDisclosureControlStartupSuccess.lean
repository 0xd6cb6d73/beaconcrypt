-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal
/-! Every supported actual startup outcome of the concrete control retains a generated native initial state. Pin hashing remains the actual shared World action with its original uniform replies and cache. This is a source-support proof, not a fabricated starting state or a positive-J conclusion. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupSuccess
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
open PqxdhSecretInputKdf (HmacSha512)
variable (hmac : HmacSha512)
variable {n : Nat}

/-- The literal pure source pin initialization returns its native pin with the original public identity and ML key. -/
theorem start (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (publicKey : Std.Array U8 1952#usize)
    (before : PqxdhRecordLiftWorld.State n)
    (outcome : RustM (core.option.Option (RegistrationWorldServerFrontend.State n RegistrationServerRoleBackend.State)) × PqxdhRecordLiftWorld.State n)
    (supported : outcome ∈ support ((RegistrationWorldServerFrontend.start created publicKey RegistrationServerRoleBackend.empty).run before)) :
    ∃ state, outcome.1 = .ok (.Some state) ∧ state.created = created ∧ state.control = created.control ∧
      state.pin.public_key = publicKey ∧ state.pin.binding.identity_public_key = created.server.server.identity ∧ state.sessions = [] := by
  simp only [RegistrationWorldServerFrontend.start, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨installed, _installed, pinned, pinSupport, returned⟩ := supported
  have pin := RegistrationWorldServerFrontend.initializePin_native
    (⟨created.server.server.identity, created.server.server.metadata.sender⟩ : pqxdh.ServerBinding) publicKey
    ((PqxdhJointDhExtractFamily.empty,
      ⟨RegistrationServerRoleBackend.empty, [], [], (installed.2, [])⟩) :
      RegistrationWorldServerReplay.Global n RegistrationServerRoleBackend.State)
  simp only [StateT.run] at pin
  rw [pin] at pinSupport
  simp only [mem_support_pure_iff] at pinSupport returned
  cases pinSupport
  cases returned
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A supported actual finishing action has a generated initial state with its same actual seed, credential and empty owners/pool/session table. -/
theorem finish (seed : PqxdhJointIdentity.IdentitySeed) (before : PqxdhRecordLiftWorld.State n)
    (outcome : Option (RegistrationNativeExperiment.Initial n Unit source) × PqxdhRecordLiftWorld.State n)
    (supported : outcome ∈ support ((AdapterServerConstructorStartup.finish (setup hmac) source 0 0#u64
      (⟨seed, credential⟩ : AdapterServerConstructorJoint.Prepared source)).run before)) :
    ∃ initial, outcome.1 = some initial ∧ initial.created.seed = seed ∧ initial.credential = credential ∧
      initial.state.beacons = [] ∧ initial.state.pool = PqxdhLiveKemBirth.empty ∧ initial.state.server.sessions = [] := by
  simp only [AdapterServerConstructorStartup.finish, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨initialized, reached, returned⟩ := supported
  obtain ⟨state, normal, created, _control, _publicKey, _identity, sessions⟩ := start _ _ before initialized reached
  rw [normal] at returned
  simp only [mem_support_pure_iff] at returned
  cases returned
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact sessions

/-- Every supported complete native startup result is a genuine generated initial state; all original seed and ROM-pin draws remain present. -/
theorem startup (outcome : Option (RegistrationNativeExperiment.Initial n Unit source))
    (supported : outcome ∈ support (RegistrationNativeExperiment.start (n := n) (setup hmac) source ensureInit 0 0#u64)) :
    ∃ initial, outcome = some initial ∧ initial.credential = credential ∧ initial.state.beacons = [] ∧
      initial.state.pool = PqxdhLiveKemBirth.empty ∧ initial.state.server.sessions = [] := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal.startup hmac] at supported
  simp only [mem_support_bind_iff, support_map] at supported
  obtain ⟨generated, _generated, final, continued, projected⟩ := supported
  obtain ⟨initial, normal, _seed, retained, owners, pool, sessions⟩ := finish hmac generated.1 generated.2 final continued
  exact ⟨initial, projected.symm.trans normal, retained, owners, pool, sessions⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupSuccess

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupSuccess.start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupSuccess.start
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupSuccess.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupSuccess.finish
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupSuccess.startup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupSuccess.startup
