-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityNativeTuple
import BeaconcryptCore.Computational.RegistrationNativePlatformNativeBundleFields
import BeaconcryptCore.Computational.PqxdhDeploymentPublishedTuple
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOutgoing
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCreate
import BeaconcryptCore.Computational.RegistrationNativeBeaconCreateEntry
import BeaconcryptCore.Computational.RegistrationNativeBeaconBirth
import BeaconcryptCore.Computational.RegistrationNativeMldsaSubstitution
import BeaconcryptCore.Computational.RegistrationWorldAuthentication
/-! The exact initialized concrete control reaches the same ordinary source frontend under its unchanged public eligibility observer. This operational rewrite does not yet prove that the event has positive probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore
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



open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor Native)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame (core)
variable {A B N P : Type}

private theorem compile_map (wire : RegistrationNativeWire.Wire) (kid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (observe : A → B) (work : OracleComp Native A) :
    RegistrationNativeFullCompiler.compile crypto wire kid bounds .P (observe <$> work) =
      Prod.map observe id <$> RegistrationNativeFullCompiler.compile crypto wire kid bounds .P work := by
  simp only [RegistrationNativeFullCompiler.compile, RegistrationNativeRawAdapter.compile,
    RegistrationNativeLedger.wrap, RegistrationNativeInterface.asModeO, simulateQ_map, StateT.run_map]
  rfl

/-- The same current initial client and original public startup value erase only the write-only old ledger from the actual typed parser tree. -/
theorem typed (wire : RegistrationNativeWire.Wire) (kid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (bit : Bool) (work : OracleComp Spec A) (before : Monitor) (observe : (A × Monitor) → B) :
    Prod.fst <$> RegistrationNativeFullCompiler.compile crypto wire kid bounds .P
      (observe <$> RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work before) =
      RegistrationNativeRawAdapter.compile wire (observe <$> core bit work before) := by
  rw [compile_map]
  have transformed := congrArg (Functor.map observe)
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerFrame.typed_program crypto wire kid bounds bit work before)
  simpa only [RegistrationNativeRawAdapter.compile, simulateQ_map, Functor.map_map, Prod.map, id_eq] using transformed

/-- Executing the literal typed interpreter keeps every native/platform poststate when the unused old ledger is erased. -/
theorem run (implementation : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT N (StateT P ProbComp)))
    (wire : RegistrationNativeWire.Wire) (kid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (bit : Bool) (work : OracleComp Spec A) (monitor : Monitor) (observe : (A × Monitor) → B) (before : N) (previous : P) :
    (fun result => ((result.1.1.1, result.1.2), result.2)) <$>
      (((simulateQ implementation (RegistrationNativeFullCompiler.compile crypto wire kid bounds .P
        (observe <$> RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor))).run before).run previous) =
      (((simulateQ implementation (RegistrationNativeRawAdapter.compile wire (observe <$> core bit work monitor))).run before).run previous) := by
  rw [← typed wire kid bounds bit work monitor observe]
  simp only [simulateQ_map, StateT.run_map]

noncomputable def implementation {n : Nat} (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential source) : QueryImpl RegistrationNativeRawAdapter.TypedSpec
      (StateT (RegistrationNativeExperiment.State n Unit source) (StateT Unit ProbComp)) :=
  RegistrationNativePlatformOrdinaryExperiment.handler setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created source owned
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)

/-- The complete configured control runtime has this exact ledger-free source tree, retaining its original startup publication and full native/platform poststate. -/
theorem ordinary {n : Nat} (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential source) (publication : RegistrationNativeExperiment.Public)
    (bit : Bool) (before : RegistrationNativeExperiment.State n Unit source) (previous : Unit) :
    (fun result => ((result.1.1.1, result.1.2), result.2)) <$>
      ((RegistrationNativePlatformOrdinaryExperiment.run setup checks RegistrationNativeConcreteCodec.wire
        RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created source owned
        configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
        configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
        (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
        RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource.bounds .P
        (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.nativeAdversary bit client publication) before).run previous) =
      (((simulateQ (implementation created owned)
        (RegistrationNativeRawAdapter.compile (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
          ((fun value => (publication, value)) <$> core bit (client publication) {}))).run before).run previous) :=
  run (implementation created owned)
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
    created.server.server.metadata.sender RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilitySource.bounds
    bit (client publication) {} (fun value => (publication, value)) before previous

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore.typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore.typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore.run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore.ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCore.ordinary
