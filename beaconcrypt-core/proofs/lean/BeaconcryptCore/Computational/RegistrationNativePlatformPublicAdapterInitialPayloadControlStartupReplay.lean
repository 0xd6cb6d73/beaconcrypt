-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartupNormal
/-! Every supported actual startup outcome of the concrete control retains a generated native initial state. Pin hashing remains the actual shared World action with its original uniform replies and cache. This is a source-support proof, not a fabricated starting state or a positive-J conclusion. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartupReplay
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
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
    (supported : outcome ∈ support ((AdapterServerConstructorStartup.finish setup source 0 0#u64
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
    (supported : outcome ∈ support (RegistrationNativeExperiment.start (n := n) setup source ensureInit 0 0#u64)) :
    ∃ initial, outcome = some initial ∧ initial.state.server.consumed = [] := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlStartupNormal.startup] at supported
  simp only [mem_support_bind_iff, support_map] at supported
  obtain ⟨generated, _generated, final, continued, projected⟩ := supported
  obtain ⟨initial, normal, consumed⟩ := finish generated.1 generated.2 final continued
  exact ⟨initial, projected.symm.trans normal, consumed⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartupReplay

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartupReplay.start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartupReplay.start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartupReplay.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartupReplay.finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartupReplay.startup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlStartupReplay.startup
