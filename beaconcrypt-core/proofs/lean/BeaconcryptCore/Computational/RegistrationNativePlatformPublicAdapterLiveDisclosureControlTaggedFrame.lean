-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeCounter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformServerPinTrace
/-! The actual tagged control's entire administrative source prefix retains its counter, complete Server pin, whole peer store and full configured pin. The source/compiler bridge is discharged from the concrete configuration's local contracts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveRegistration reservePeer reserveFrame reservePackets allocateJoin erased)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel (keyView)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeServer (Allowed)
attribute [local instance] material platform allocator ed sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
variable {n : Nat} {A : Type} (sharedTag : RootOutput) (hmac : HmacSha512)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source)
local notation "Native" => RegistrationNativeExperiment.State n Unit source
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveFrame
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
local notation "allocation" => RegistrationNativePlatformExtractedSdkBuildNormal.allocation allocateJoin
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "baseImpl" => RegistrationNativePlatformExperiment.handler (n := n) coins (setup sharedTag hmac) checks wire route
  (representation sharedTag hmac) created source owned keyView () allocation reserveRegistration reservePeer erased helper writer

private theorem base (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : Allowed query) :
    implementation (n := n) sharedTag hmac created owned query = baseImpl query := by
  cases query with
  | inl coin => rfl
  | inr request => cases request <;> first | rfl | exact allowed.elim

/-- Every literal administrative callback preserves these exact current-source fields and full Server pin. -/
theorem query (request : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : Allowed request)
    (before : Native)
    (previous : Unit) (result : (RegistrationNativeRawAdapter.TypedSpec.Range request × Native) × Unit)
    (supported : result ∈ support (((implementation sharedTag hmac created owned request).run before).run previous)) :
    result.1.2.server.control = before.server.control ∧ result.1.2.server.pin = before.server.pin ∧
      result.1.2.server.world.world.1.server = before.server.world.world.1.server := by
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.cryptography sharedTag hmac
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations hmac
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto sharedTag hmac
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal hmac
  let configuration := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration sharedTag hmac
  have actual := supported
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.configured] at actual
  rw [← RegistrationNativePlatformExtractedExperiment.handler_source (n := n) (setup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire route
    configuration.agreement.representation created source owned configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    configuration.sealLength configuration.openLength configuration.converted configuration.edFunctional] at actual
  have counter := RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeCounter.query (setup sharedTag hmac) configuration created owned request allowed before previous result actual
  have store := RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeServer.query (setup sharedTag hmac) configuration created owned request allowed before previous result actual
  rw [base sharedTag hmac created owned request allowed] at supported
  have pin := RegistrationNativePlatformServerPinTrace.handler_pin coins (setup sharedTag hmac) checks wire route (representation sharedTag hmac)
    created owned keyView () allocation reserveRegistration reservePeer erased helper writer request before previous result supported
  exact ⟨counter, pin, store⟩

/-- Adaptive preparation retains the same source fields, with every reached source and platform poststate. -/
theorem program (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (allowed : work.AllQueriesSatisfy Allowed)
    (before : Native)
    (previous : Unit) (result : (A × Native) × Unit)
    (supported : result ∈ support (((simulateQ (implementation sharedTag hmac created owned) work).run before).run previous)) :
    result.1.2.server.control = before.server.control ∧ result.1.2.server.pin = before.server.pin ∧
      result.1.2.server.world.world.1.server = before.server.world.world.1.server := by
  induction work using OracleComp.inductionOn generalizing before previous result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact ⟨rfl, rfl, rfl⟩
  | query_bind q next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at allowed
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, called, continued⟩ := supported
    obtain ⟨counter, pin, store⟩ := query sharedTag hmac created owned q allowed.1 before previous middle called
    obtain ⟨counterLater, pinLater, storeLater⟩ := ih middle.1.1 (allowed.2 middle.1.1) middle.1.2 middle.2 result continued
    exact ⟨counterLater.trans counter, pinLater.trans pin, storeLater.trans store⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.program
