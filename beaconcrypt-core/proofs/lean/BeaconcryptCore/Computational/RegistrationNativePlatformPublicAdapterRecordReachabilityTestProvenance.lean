-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestSchedule
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The exact honest registration prefix retains its actual Build-root correspondence and honest Beacon KEM row/decapsulation source receipt. These existing source facts are retained explicitly for the admitted-Test reachability event. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProvenance
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core embed modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual serverLoop beaconLoop publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
variable {n : Nat} {A B : Type}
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
  RegistrationNativePlatformSourceAccept.accept
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup

open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (testHandle testLeft testRight testLeftSlice testRightSlice test_messages_admissible test_source_bytes test)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend (runFrom handler)



local notation "taggedRepresentation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "Owners" => RegistrationNativeBeaconFrontend.State control
local notation "Env" => RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State
private abbrev Response := PqxdhServerRegistrationPublication.Response
private abbrev PrefixResult (n : Nat) := ((Option Response × Ledger) × Native n) × Unit
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken (createdOutcomes created_outcomes)

/-- The accepted RootProvenance source receipt is kept at the actual honest Build prefix. -/
def RootProvenance (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created) (result : PrefixResult n) : Prop :=
  ∃ encoded response owner pending oneTime token pin cache,
      result.1.1.1 = some ⟨encoded, 1#u64⟩ ∧
      RegistrationNativeWire.readResponse wire encoded = some (RegistrationNativeWire.responsePacket response) ∧
      result.1.2.beacons[0]? = some owner ∧ owner.phase = .initSent pending oneTime ∧
      Nonempty (RegistrationNativeMatchedServerInput.Receipt (n := n) (taggedSetup sharedTag hmac) checks wire route
        (taggedRepresentation sharedTag hmac) created owner oneTime token pin cache) ∧
      ∀ (adDigest : CtxRomAuth.CtxDigest) (owners : Owners) (env : Env) (middle : (Native n))
        (agreed : ((RustM agreement.AgreementEffect × Owners) × Env) × (Native n)),
        middle.pool.keys = result.1.2.pool.keys →
        agreed ∈ support ((simulateQ (RegistrationNativeExperiment.trusted (taggedSetup sharedTag hmac) checks
            (taggedRepresentation sharedTag hmac) created control)
          (((simulateQ (RegistrationNativeBeaconFrontend.agreement (n := n) (taggedSetup sharedTag hmac) owner oneTime)
            (RegistrationAgreementExecutor.beacon (RegistrationResponseExecutor.acceptedResponse pending
              (RegistrationNativeWire.responsePacket response) adDigest))).run owners).run env)).run middle) →
        ∃ completed beaconInitial, agreed.1.1.1 = .ok (.BeaconComplete completed) ∧
          completed.root.bytes = token.agreement.root.bytes ∧
          registration.begin_beacon_completion completed = .ok beaconInitial

/-- The accepted KemProvenance source receipt is kept at the actual honest Build prefix. -/
def KemProvenance (sharedTag : RootOutput) (hmac : HmacSha512) (outcome : Option (PrefixResult n)) : Prop :=
  ∃ result owner pair, outcome = some result ∧ result.1.2.beacons[0]? = some owner ∧
      result.1.2.pool.keys[owner.kemHandle]? = some pair ∧ pair.1 = owner.kemPublic ∧
      (∀ (seed : PqxdhJointIdentity.IdentitySeed) (key : Std.Array U8 1184#usize),
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreementSource.callbacks sharedTag hmac seed (.encapsulate (.Some key)) =
          pure (.Some (PqxdhAcceptedRegistration.ciphertextArray PqxdhHypothesisWitness.zeroCiphertext, PqxdhRootTableInitialization.rootArray sharedTag))) ∧
      ∀ (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (oneTime : PqxdhJointGapDh.ScalarBytes)
        (owners : RegistrationNativeBeaconFrontend.State control)
        (env : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
        (later : (Native n)) (_rows : later.pool.keys = result.1.2.pool.keys) (ciphertext : Std.Array U8 1088#usize),
        (simulateQ (RegistrationNativeExperiment.trusted (taggedSetup sharedTag hmac) checks (taggedRepresentation sharedTag hmac) created control)
          (((RegistrationNativeBeaconFrontend.agreement (n := n) (taggedSetup sharedTag hmac) owner oneTime (.decapsulate (.Some ciphertext))).run
            owners).run env)).run later =
          pure (((.Some (PqxdhRootTableInitialization.rootArray sharedTag), owners),
            { env with requests := env.requests ++ RegistrationWorldAgreement.recorded (.decapsulate (.Some ciphertext)) }),
            { later with pool := PqxdhLiveKemBirth.record (.decapsulate owner.kemHandle (PqxdhPhase2InputBytes.ciphertext ciphertext)) (some sharedTag) later.pool })

/-- Every actual supported honest Build prefix has the same accepted KEM-leaf and root-agreement provenance, without a primitive or successful-run hypothesis at the fixture endpoint. -/
theorem prefix_provenance (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (before : PrefixResult n)
    (supported : some (created, before) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds)) :
    RootProvenance sharedTag hmac created before ∧ KemProvenance sharedTag hmac (some before) ∧
      Nonempty (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.BuildReceipt sharedTag hmac created before) := by
  have ordinary : some before ∈ support
      (RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.outcomes (n := n) sharedTag hmac bounds) := by
    rw [← created_outcomes, support_map]
    exact ⟨some (created, before), supported, rfl⟩
  exact ⟨RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAgreement.finish_root sharedTag hmac bounds created before supported,
    RegistrationNativePlatformPublicAdapterRecordReachabilityFinishRoot.finish_decapsulates sharedTag hmac bounds (some before) ordinary,
    RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.build_receipt sharedTag hmac bounds created before supported⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProvenance.RootProvenance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProvenance.RootProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProvenance.KemProvenance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProvenance.KemProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProvenance.prefix_provenance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProvenance.prefix_provenance
