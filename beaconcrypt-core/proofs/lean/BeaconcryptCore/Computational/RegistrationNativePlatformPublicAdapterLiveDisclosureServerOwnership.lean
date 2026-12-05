-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformHashReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformExperiment
import BeaconcryptCore.Computational.RegistrationNativeBeaconCreateEntry
/-! Actual owner/environment work preserves the Server control, complete pin, replay set and one-use token table for arbitrary source primitives. Full World, owner and external poststates remain unchanged by this projection. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerOwnership
variable {n : Nat} {I KemSK Platform A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
def image (state : Native) := (state.server.control, state.server.pin, state.server.consumed, state.server.sessions)

/-- Every actual local crypto/World callback preserves the Server control, immutable pin and owned replay/token tables. -/
private theorem trusted (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain) (before : Native)
    (result : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query × Native)
    (supported : result ∈ support ((RegistrationNativeExperiment.trusted setup checks representation created source query).run before)) :
    image result.2 = image before := by
  cases query with
  | inl query =>
    simp only [RegistrationNativeExperiment.trusted, RegistrationNativeExperiment.world, RegistrationNativeExperiment.server,
      StateT.run, Functor.map_map, support_map] at supported
    obtain ⟨inner, _called, returned⟩ := supported
    cases returned
    rfl
  | inr query =>
    simp only [RegistrationNativeExperiment.trusted, StateT.run, mem_support_bind_iff] at supported
    obtain ⟨inner, _called, returned⟩ := supported
    simp only [mem_support_pure_iff] at returned
    cases returned
    rfl

/-- Complete adaptive local callback trees retain those actual Server ownership coordinates. -/
private theorem program (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A) (before : Native) (result : A × Native)
    (supported : result ∈ support ((simulateQ (RegistrationNativeExperiment.trusted setup checks representation created source) work).run before)) :
    image result.2 = image before := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨inner, called, continued⟩ := supported
    exact (ih inner.1 inner.2 result continued).trans (trusted setup checks representation created query before inner called)

/-- The actual native owner/environment restoration changes none of the Server's source replay or one-use token ownership. -/
theorem beacon (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A)
    (before : Native) (result : A × Native)
    (supported : result ∈ support ((RegistrationNativeExperiment.beacon setup checks representation created work).run before)) :
    image result.2 = image before := by
  simp only [RegistrationNativeExperiment.beacon, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨inner, called, returned⟩ := supported
  simp only [mem_support_pure_iff] at returned
  cases returned
  exact program setup checks representation created _ before inner called

/-- Genuine source probability lifting keeps the same ownership frame while retaining every platform poststate. -/
theorem platform (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A)
    (before : Native) (previous : Platform) (result : (A × Native) × Platform)
    (supported : result ∈ support (((RegistrationNativePlatformExperiment.liftNative coins
      (RegistrationNativeExperiment.beacon setup checks representation created work)).run before).run previous)) :
    image result.1.2 = image before := by
  exact beacon setup checks representation created work before result.1
    (RegistrationNativePlatformHashReceipt.native_support coins _ _ previous result.2 supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerOwnership
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerOwnership.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerOwnership.beacon
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerOwnership.platform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerOwnership.platform
