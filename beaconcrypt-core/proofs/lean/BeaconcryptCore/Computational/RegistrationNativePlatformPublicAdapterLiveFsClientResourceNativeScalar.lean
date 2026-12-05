-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar
import BeaconcryptCore.Computational.RegistrationNativeKemBackend
/-! Actual non-KEM Server agreement primitive sampling costs; no whole native or provider bound is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar
variable {I KemSK : Type} {base : OracleSpec I}
private theorem pure_apply {S A : Type} (value : A) (before : S) :
    (pure value : StateT S ProbComp A) before = pure (value, before) := rfl
/-- Actual Server ephemeral generation is the sole nonzero non-KEM primitive class. -/
def serverCost : RegistrationNativeKemInterface.OtherSpec.Domain → Nat
  | .generate _ => 32
  | _ => 0
/-- The actual native non-KEM primitive keeps its full role state and concrete scalar sampler. -/
theorem server_draws (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : RegistrationServerRoleBackend.State) :
    ((RegistrationNativeKemBackend.serverOther setup checks representation seed query).run before).IsTotalQueryBound (serverCost query) := by
  cases query with
  | convertPublic key => trivial
  | convertSecret role => cases role <;> trivial
  | dh request =>
    cases role : request.secret_role <;> simp [RegistrationNativeKemBackend.serverOther,
      RegistrationNativeKemInterface.OtherRequest.primitive, RegistrationServerRoleBackend.native,
      RegistrationServerRoleBackend.localBackend, role, StateT.run, pure_apply, serverCost, IsTotalQueryBound]
  | generate role =>
    cases role
    simpa only [RegistrationNativeKemBackend.serverOther, RegistrationNativeKemInterface.OtherRequest.primitive,
      RegistrationServerRoleBackend.native, RegistrationServerRoleBackend.localBackend, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff, serverCost] using PqxdhServerAuthSourceCosts.generate_uniform setup
/-- The actual Beacon uses its already supplied local scalars; its non-KEM primitives make no fresh scalar draw. -/
theorem beacon_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK) (scalar : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : RegistrationNativeKemBackend.Beacon) :
    ((RegistrationNativeKemBackend.beaconOther setup scalar query).run before).IsTotalQueryBound 0 := by
  cases query with
  | convertPublic key => trivial
  | convertSecret role => cases role <;> trivial
  | generate role => cases role; trivial
  | dh request =>
    cases role : request.secret_role <;> simp [RegistrationNativeKemBackend.beaconOther,
      RegistrationNativeKemInterface.OtherRequest.primitive, RegistrationBeaconRoleBackend.native,
      RegistrationBeaconRoleBackend.localBackend, role, StateT.run, pure_apply, IsTotalQueryBound]



end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.serverCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.serverCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.server_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.server_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.beacon_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.beacon_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.server_draws includes [
  BeaconcryptCore.Computational.PqxdhServerAuthSourceCosts.generate_uniform]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeKemBackend.serverOther includes [
  BeaconcryptCore.Computational.RegistrationServerRoleBackend.native]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeKemBackend.beaconOther includes [
  BeaconcryptCore.Computational.RegistrationBeaconRoleBackend.native]
