-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal
/-! Every supported actual stronger-source startup has its genuinely empty consumed-ID table. The source retains the original seed and pin-hash sampling; no initialized state is supplied as a premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupReplay
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
open PqxdhSecretInputKdf (HmacSha512)
variable (hmac : HmacSha512)
variable {n : Nat}

/-- The literal source startup retains the constructor's original replay table on every actual shared pin-hash outcome. -/
theorem start (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (publicKey : Std.Array U8 1952#usize)
    (before : PqxdhRecordLiftWorld.State n)
    (outcome : RustM (core.option.Option (RegistrationWorldServerFrontend.State n RegistrationServerRoleBackend.State)) × PqxdhRecordLiftWorld.State n)
    (supported : outcome ∈ support ((RegistrationWorldServerFrontend.start created publicKey RegistrationServerRoleBackend.empty).run before)) :
    ∃ state, outcome.1 = .ok (.Some state) ∧ state.consumed = created.consumed := by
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
  exact ⟨_, rfl, rfl⟩

/-- Every supported actual finishing action retains the original empty replay table in its native initial state. -/
theorem finish (seed : PqxdhJointIdentity.IdentitySeed) (before : PqxdhRecordLiftWorld.State n)
    (outcome : Option (RegistrationNativeExperiment.Initial n Unit source) × PqxdhRecordLiftWorld.State n)
    (supported : outcome ∈ support ((AdapterServerConstructorStartup.finish (setup hmac) source 0 0#u64
      (⟨seed, credential⟩ : AdapterServerConstructorJoint.Prepared source)).run before)) :
    ∃ initial, outcome.1 = some initial ∧ initial.state.server.consumed = [] := by
  simp only [AdapterServerConstructorStartup.finish, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨initialized, reached, returned⟩ := supported
  obtain ⟨state, normal, consumed⟩ := start _ _ before initialized reached
  rw [normal] at returned
  simp only [mem_support_pure_iff] at returned
  cases returned
  exact ⟨_, rfl, consumed⟩

/-- Every supported complete actual native startup result has its genuinely empty consumed-ID table; all original seed and ROM-pin draws remain present. -/
theorem startup (outcome : Option (RegistrationNativeExperiment.Initial n Unit source))
    (supported : outcome ∈ support (RegistrationNativeExperiment.start (n := n) (setup hmac) source ensureInit 0 0#u64)) :
    ∃ initial, outcome = some initial ∧ initial.state.server.consumed = [] := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupNormal.startup hmac] at supported
  simp only [mem_support_bind_iff, support_map] at supported
  obtain ⟨generated, _generated, final, continued, projected⟩ := supported
  obtain ⟨initial, normal, consumed⟩ := finish hmac generated.1 generated.2 final continued
  exact ⟨initial, projected.symm.trans normal, consumed⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupReplay

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupReplay.start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupReplay.start
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupReplay.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupReplay.finish
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupReplay.startup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartupReplay.startup
