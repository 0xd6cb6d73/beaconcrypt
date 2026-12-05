-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformOpaqueNative
/-! Actual successful startup supplies the empty owner/session/counter state used by selected-demand provenance. The symbolic cold state restores the literal native hidden frame and completed material table. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup
open PqxdhServerAuthExperiment (Setup)
variable {n : Nat} {I KemSK Platform : Type} {base : OracleSpec I}
/-- Every actual successful startup has empty owners and session capabilities and has not parsed any Accept. -/
theorem startup_shape (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (identity : PqxdhJointIdentity.PublicIdentity) (before reached : PqxdhRecordLiftWorld.State n)
    (started : RegistrationNativePublicStartup.Started source)
    (supported : (some started, reached) ∈ support
      ((RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKeyId identity).run before)) :
    started.frontend.beacons = [] ∧ started.frontend.parsedAccepts = 0 ∧ started.frontend.server.sessions = [] := by
  simp only [RegistrationNativePublicStartupFrame.startup, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨constructed, _construction, continued⟩ := supported
  cases made : constructed.1.1 with
  | none => simp [made, StateT.run_pure] at continued
  | some created =>
    simp only [made, StateT.run_bind, mem_support_bind_iff] at continued
    obtain ⟨generated, _generation, finished⟩ := continued
    cases key : generated.1 with
    | none => simp [key, StateT.run_pure] at finished
    | some credential =>
      simp only [key, StateT.run_bind, mem_support_bind_iff, StateT.run_pure, mem_support_pure_iff] at finished
      obtain ⟨_initialized, _initialization, equal⟩ := finished
      cases Option.some.inj (congrArg Prod.fst equal)
      exact ⟨rfl, rfl, rfl⟩
/-- Construct the symbolic cold state from the actual startup frontend, eager material cache and reached World. -/
noncomputable def cold (source : RegistrationNativeMldsa.Source) (budget : PqxdhDeploymentInterface.Budget)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
    (previous : Platform) (started : RegistrationNativePublicStartup.Started source)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) :
    RegistrationNativePlatformSecretWordOrdinary.State source Platform ×
      RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State (budget.cap 4 + budget.cap 5) KemSK :=
  ((⟨⟨started.frontend.server.control, started.frontend.server.pin, started.frontend.server.consumed, []⟩,
      started.frontend.beacons, started.frontend.environment, started.frontend.parsedAccepts⟩, previous),
    ⟨RegistrationNativePlatformG3UniformOpaqueNative.privateState (KemSK := KemSK)
      (none : RegistrationNativeKemSwitchSource.Phase) budget materials,
      (RegistrationNativeSecretWordKemPool.empty, none), reached⟩)
/-- Actual successful startup makes the constructed symbolic state project to exactly the original native hidden cold state. -/
theorem cold_native (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (identity : PqxdhJointIdentity.PublicIdentity) (budget : PqxdhDeploymentInterface.Budget)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) (previous : Platform)
    (before reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5))
    (started : RegistrationNativePublicStartup.Started source)
    (supported : (some started, reached) ∈ support
      ((RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKeyId identity).run before))
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.project source candidate
      (cold (KemSK := KemSK) source budget materials previous started reached) =
    ((started.frontend, previous),
      (RegistrationNativePlatformG3UniformOpaqueNative.privateState (KemSK := KemSK)
        (none : RegistrationNativeKemSwitchSource.Phase) budget materials, reached)) := by
  have shape := startup_shape setup source ensureInit identityIndex serverKeyId identity before reached started supported
  rcases started with ⟨credential, ⟨⟨control, pin, consumed, sessions⟩, beacons, environment, counter⟩⟩
  cases shape.2.2
  rfl
/-- All source-provenance initial conditions follow from actual startup and the constructed empty genuine KEM pool. -/
theorem cold_conditions (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (identity : PqxdhJointIdentity.PublicIdentity) (budget : PqxdhDeploymentInterface.Budget)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) (previous : Platform)
    (before reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5))
    (started : RegistrationNativePublicStartup.Started source)
    (supported : (some started, reached) ∈ support
      ((RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKeyId identity).run before))
 :
    (cold (KemSK := KemSK) source budget materials previous started reached).1.1.beacons = [] ∧
    (cold (KemSK := KemSK) source budget materials previous started reached).2.kem.1.keys = [] ∧
    (cold (KemSK := KemSK) source budget materials previous started reached).1.1.parsedAccepts = 0 ∧
    (cold (KemSK := KemSK) source budget materials previous started reached).2.kem.2 = none := by
  have shape := startup_shape setup source ensureInit identityIndex serverKeyId identity before reached started supported
  exact ⟨shape.1, rfl, shape.2.1, rfl⟩
#guard_full_output_values cold includes [RegistrationNativePlatformG3UniformOpaqueNative.privateState, RegistrationNativeG3AuditTraceRun.cold, RegistrationNativeSelectiveHiddenInterpreter.initial, RegistrationNativeSecretWordKemPool.empty]
#guard_full_output_values cold_native includes [startup_shape, cold]
#guard_full_output_values cold_conditions includes [startup_shape, cold]
#guard_full_output_values startup_shape excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values cold excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values cold_native excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values cold_conditions excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.startup_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.startup_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold_conditions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold_conditions
