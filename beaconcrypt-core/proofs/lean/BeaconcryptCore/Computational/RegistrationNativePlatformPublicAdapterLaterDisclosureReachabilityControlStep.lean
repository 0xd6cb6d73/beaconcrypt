-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! Each ordinary callback is its actual original raw typed source query and one exact full-ledger append. The same reached native and platform states are retained for the following honest registration callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core handler embed modeEmbed)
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



private abbrev Base (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (Tagged sharedTag hmac) created owned






private abbrev Packet (sharedTag : RootOutput) (hmac : HmacSha512) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
    (taggedSetup sharedTag hmac) (Tagged sharedTag hmac).generator (Tagged sharedTag hmac).view () 0 0#u64 ())}
private abbrev Ready := AdapterServerConstructorInitialized.Ready n Unit Unit control


private abbrev History := RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit
private abbrev Value := Option RawCtxSourceSend.Encrypted
private abbrev HighResult (sharedTag : RootOutput) (hmac : HmacSha512) (initial : RegistrationNativeExperiment.Initial n Unit control) :=
  (Value × Ledger) × (Base (n := n) sharedTag hmac initial.created initial.credential × History)
private abbrev Output := RustM ((Value × Ledger) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects Unit) ×
  (RegistrationNativePlatformSdkReification.Backend n Unit ×
    ((Unit × RegistrationNativePlatformPublicAdapterSourceEvents.Log n Unit Unit Unit) × History))

private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request

open RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend (runFrom)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary)

/-- One exact original native public query runs through the raw typed parser and actual control source callbacks, retaining its complete native/platform poststate. -/
noncomputable def rawRun (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (selected : RegistrationNativeInterface.Spec.Domain)
    (before : Native n) (previous : Unit) :
    ProbComp ((RegistrationNativeInterface.Spec.Range selected × Native n) × Unit) :=
  (((simulateQ (implementation sharedTag hmac created owned)
    (RegistrationNativeRawAdapter.compile wire (RegistrationNativeInterface.Spec.query selected))).run before).run previous)

/-- Every actual ordinary source query appends its exact original full native reply to the same incoming ledger. -/
theorem ordinary_step (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (selected : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (before : Native n) (previous : Unit) :
    runFrom sharedTag hmac created owned bounds ledger ((Ordinary .P).query selected) before previous =
      (fun result => (((RegistrationNativeInterface.project .P (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore selected)) result.1.1,
        RegistrationNativeLedger.record ledger ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore selected), result.1.1⟩), result.1.2), result.2)) <$>
      (((simulateQ (implementation sharedTag hmac created owned)
        (RegistrationNativeRawAdapter.compile wire (RegistrationNativeInterface.Spec.query
          (RegistrationNativePlatformPublicAdapterInterface.nativeCore selected)))).run before).run previous) := by
  simp only [runFrom, simulateQ_spec_query]
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.query]
  simp only [simulateQ_map, StateT.run_map]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep.ordinary_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep.ordinary_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep.rawRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep.rawRun
