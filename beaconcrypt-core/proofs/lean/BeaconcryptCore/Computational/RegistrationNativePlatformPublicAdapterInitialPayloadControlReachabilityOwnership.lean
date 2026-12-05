-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCreate
import BeaconcryptCore.Computational.RegistrationNativePlatformHashReceipt
import BeaconcryptCore.Computational.RegistrationNativeBeaconCreateEntry
import BeaconcryptCore.Computational.RegistrationNativeBeaconBirth
/-! The exact initialized concrete control reaches the same ordinary source frontend under its unchanged public eligibility observer. This operational rewrite does not yet prove that the event has positive probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOwnership
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
open RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
open RegistrationNativePlatformPublicAdapterInitialPayloadControlClient (client)
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto originalGenerators originalLocal originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.fallback beaconStandard serverStandard



variable {n : Nat} {Platform A : Type}
local notation "Native" => RegistrationNativeExperiment.State n Unit source

def image (state : Native) := (state.server.control, state.server.pin, state.server.consumed, state.server.sessions)

/-- Every actual local crypto/World callback preserves the Server control, immutable pin and owned replay/token tables. -/
theorem trusted (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (query : (RegistrationNativeBeaconFrontend.Trusted n Unit).Domain) (before : Native)
    (result : (RegistrationNativeBeaconFrontend.Trusted n Unit).Range query × Native)
    (supported : result ∈ support ((RegistrationNativeExperiment.trusted setup checks configuration.agreement.representation created source query).run before)) :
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
theorem program (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n Unit) A) (before : Native) (result : A × Native)
    (supported : result ∈ support ((simulateQ (RegistrationNativeExperiment.trusted setup checks configuration.agreement.representation created source) work).run before)) :
    image result.2 = image before := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨inner, called, continued⟩ := supported
    exact (ih inner.1 inner.2 result continued).trans (trusted created query before inner called)

/-- The actual native owner/environment restoration changes none of the Server's source replay or one-use token ownership. -/
theorem beacon (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (work : RegistrationNativeBeaconFrontend.M n Unit source RegistrationServerRoleBackend.State A)
    (before : Native) (result : A × Native)
    (supported : result ∈ support ((RegistrationNativeExperiment.beacon setup checks configuration.agreement.representation created work).run before)) :
    image result.2 = image before := by
  simp only [RegistrationNativeExperiment.beacon, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨inner, called, returned⟩ := supported
  simp only [mem_support_pure_iff] at returned
  cases returned
  exact program created _ before inner called

/-- Genuine source probability lifting keeps the same ownership frame while retaining every platform poststate. -/
theorem platform (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (work : RegistrationNativeBeaconFrontend.M n Unit source RegistrationServerRoleBackend.State A)
    (before : Native) (previous : Platform) (result : (A × Native) × Platform)
    (supported : result ∈ support (((RegistrationNativePlatformExperiment.liftNative coins
      (RegistrationNativeExperiment.beacon setup checks configuration.agreement.representation created work)).run before).run previous)) :
    image result.1.2 = image before := by
  exact beacon created work before result.1
    (RegistrationNativePlatformHashReceipt.native_support coins _ _ previous result.2 supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOwnership

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOwnership.trusted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOwnership.trusted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOwnership.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOwnership.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOwnership.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOwnership.beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOwnership.platform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOwnership.platform
