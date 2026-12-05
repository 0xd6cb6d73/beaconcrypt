-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAgreement
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAux
import BeaconcryptCore.Computational.RegistrationNativeInitializerFields

/-! Every supported honest tagged registration prefix enters Beacon initial-chain derivation at the consumed Server token's root. Resuming the actual reached Beacon initializer and the canonical Server initializer at that token root gives complementary concrete initial chains with zero counters. Initial-record opening, the actual advanced Server kernel and final session installation remain separate obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinish
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken (createdOutcomes created_outcomes build_token)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBeaconAgreement (beacon_agreed)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (core)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload prefixClient)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration (outcomes prefix_reached)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (ensureInit)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData (array)
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run

local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "taggedRepresentation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "Response" => PqxdhServerRegistrationPublication.Response
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
local notation "Env" => RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State
local notation "Owners" => RegistrationNativeBeaconFrontend.State control
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit control

/-- The actual reached Beacon initializer has the complementary zero-position chains of the consumed Server token's root. -/
theorem finish_initial (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (result : ((Option Response × Ledger) × Native) × Unit)
    (supported : some (created, result) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds)) :
    ∃ encoded response owner pending oneTime token pin cache,
      result.1.1.1 = some ⟨encoded, 1#u64⟩ ∧
      RegistrationNativeWire.readResponse wire encoded = some (RegistrationNativeWire.responsePacket response) ∧
      result.1.2.beacons[0]? = some owner ∧ owner.phase = .initSent pending oneTime ∧
      Nonempty (RegistrationNativeMatchedServerInput.Receipt (n := n) (taggedSetup sharedTag hmac) checks wire route
        (taggedRepresentation sharedTag hmac) created owner oneTime token pin cache) ∧
      ∀ (adDigest : CtxRomAuth.CtxDigest) (owners : Owners) (env : Env) (middle : Native)
        (agreed : ((RustM agreement.AgreementEffect × Owners) × Env) × Native),
        middle.pool.keys = result.1.2.pool.keys →
        agreed ∈ support ((simulateQ (RegistrationNativeExperiment.trusted (taggedSetup sharedTag hmac) checks
            (taggedRepresentation sharedTag hmac) created control)
          (((simulateQ (RegistrationNativeBeaconFrontend.agreement (n := n) (taggedSetup sharedTag hmac) owner oneTime)
            (RegistrationAgreementExecutor.beacon (RegistrationResponseExecutor.acceptedResponse pending
              (RegistrationNativeWire.responsePacket response) adDigest))).run owners).run env)).run middle) →
        ∃ completed beaconInitial beaconKernel serverKernel,
          agreed.1.1.1 = .ok (.BeaconComplete completed) ∧
          completed.root.bytes = token.agreement.root.bytes ∧
          registration.begin_beacon_completion completed = .ok beaconInitial ∧
          pqxdh.concrete.resume_initial_ratchet_kdf beaconInitial.pending
            (RawCtxSourceHkdf.initialResponse (taggedSetup sharedTag hmac).source.crypto
              ⟨completed.root.bytes, ratchet.INITIAL_RATCHET_INFO⟩) = .ok beaconKernel ∧
          BeaconcryptCore.Refinement.PqxdhConcreteSession.initializeServer token.agreement.root.bytes
            (RawCtxSourceHkdf.initialResponse (taggedSetup sharedTag hmac).source.crypto) = .ok serverKernel ∧
          beaconKernel.refined.send_chain = serverKernel.refined.receive_chain ∧
          beaconKernel.refined.receive_chain = serverKernel.refined.send_chain ∧
          beaconKernel.refined.control.send_sequence = 0#u64 ∧
          beaconKernel.refined.control.receive_sequence = 0#u64 ∧
          serverKernel.refined.control.send_sequence = 0#u64 ∧
          serverKernel.refined.control.receive_sequence = 0#u64 := by
  obtain ⟨encoded, response, owner, pending, oneTime, token, pin, cache,
    reply, decoded, found, phase, receipt, rootAt⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAgreement.finish_root
      sharedTag hmac bounds created result supported
  refine ⟨encoded, response, owner, pending, oneTime, token, pin, cache,
    reply, decoded, found, phase, receipt, ?_⟩
  intro adDigest owners env middle agreed rows called
  obtain ⟨completed, beaconInitial, completedEq, rootEq, began⟩ := rootAt adDigest owners env middle agreed rows called
  obtain ⟨beaconKernel, serverKernel, beaconRun, serverRun, send, receive, bs, br, ss, sr⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAux.initial_pair
      sharedTag hmac token.agreement.root.bytes
  have fields := RegistrationNativeInitializerFields.beacon completed beaconInitial began
  refine ⟨completed, beaconInitial, beaconKernel, serverKernel, completedEq, rootEq, began,
    ?_, serverRun, send, receive, bs, br, ss, sr⟩
  rw [fields.2.1, rootEq]
  simpa only [BeaconcryptCore.Refinement.PqxdhConcreteSession.initializeBeacon_eq] using beaconRun

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinish.finish_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinish.finish_initial
