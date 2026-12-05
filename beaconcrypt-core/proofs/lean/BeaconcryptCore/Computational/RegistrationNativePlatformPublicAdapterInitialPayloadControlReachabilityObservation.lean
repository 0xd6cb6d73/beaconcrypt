-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityFlow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace

/-! The actual ordinary runtime observation retains startup publication and the original legacy ledger. Eligibility follows from the literal four source callbacks after erasing only that write-only ledger. The final initialized endpoint must obtain empty stores from actual startup. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityObservation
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


variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit source
local notation "runtime" => RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore.implementation
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "codec" => RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (nativeAdversary publicResult)

noncomputable def original (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source)
    (publication : RegistrationNativeExperiment.Public) (bit : Bool) (before : Native) (previous : Unit) :=
  ((simulateQ (runtime created owned) (RegistrationNativeFullCompiler.compile crypto wire created.server.server.metadata.sender
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource.bounds .P
    (nativeAdversary bit RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.client publication))).run before).run previous

/-- This is the literal configured ordinary source runtime, before the public observer or legacy-ledger projection. -/
theorem original_source (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source)
    (publication : RegistrationNativeExperiment.Public) (bit : Bool) (before : Native) (previous : Unit) :
    original created owned publication bit before previous =
      (RegistrationNativePlatformOrdinaryExperiment.run setup checks RegistrationNativeConcreteCodec.wire
        RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created source owned
        configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
        configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
        (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
        RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource.bounds .P
        (nativeAdversary bit RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.client publication) before).run previous := rfl

/-- The original ordinary runtime keeps all its legacy ledger data and source poststates while its same public observation satisfies unchanged eligibility. -/
theorem ordinary (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (owned : RegistrationNativeMldsa.Credential source)
    (publication : RegistrationNativeExperiment.Public) (bit : Bool) (before : Native)
    (noOwners : before.beacons = []) (empty : before.server.consumed = []) (previous : Unit)
    (result : (((RegistrationNativeExperiment.Public × (Bool × Monitor)) × RegistrationNativeLedger.State) × Native) × Unit)
    (supported : result ∈ support (original created owned publication bit before previous)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligibilityEvent crypto codec
      (publicResult result.1.1.1) = true := by
  have projected : ((result.1.1.1,result.1.2),result.2) ∈ support
      (((simulateQ (runtime created owned) (RegistrationNativeRawAdapter.compile wire
        ((fun value => (publication,value)) <$>
          RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.core bit
            (RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.client publication) {}))).run before).run previous) := by
    rw [← RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore.run (runtime created owned) wire
      created.server.server.metadata.sender RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource.bounds
      bit (RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.client publication) {} (fun value => (publication,value)) before previous]
    rw [support_map]
    exact Set.mem_image_of_mem _ supported
  have compiled : RegistrationNativeRawAdapter.compile wire
      ((fun value => (publication,value)) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.core bit
          (RegistrationNativePlatformPublicAdapterInitialPayloadControlClient.client publication) {}) =
      (fun value => (publication,value)) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram.program wire bit
          (array 32#usize publication.identity.ed25519).to_slice publication.mldsaPublic.to_slice publication.serverKeyId := by
    have transported := congrArg (Functor.map (fun value => (publication,value)))
      (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityProgram.client wire bit publication)
    simpa only [RegistrationNativeRawAdapter.compile, simulateQ_map] using transported
  rw [compiled] at projected
  simp only [simulateQ_map, StateT.run_map, support_map] at projected
  obtain ⟨called, sourceCall, returned⟩ := projected
  have qualified := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityFlow.program created owned bit
    (array 32#usize publication.identity.ed25519) publication.mldsaPublic publication.serverKeyId
    before noOwners empty previous called sourceCall
  have selected := congrArg (fun value => value.1.1.2.2.selected) returned
  change RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligible crypto codec result.1.1.1.2.2.selected = true
  rw [← selected]
  exact qualified

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityObservation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityObservation.ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityObservation.ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityObservation.original_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityObservation.original_source
