-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The honest non-first target uses exactly one ordinary sender callback in either direction. Its exact full ledger append preserves the already derived public registration designation, retaining the same incoming native and platform states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlWarm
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

open RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep (rawRun)
open RegistrationNativePlatformPublicAdapterInterface (nativeCore nativeCommand)

open RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation (position budget)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (warmup warmupCount testHandle)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend (runFrom)
open RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep (ordinary_step)
open RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlFrame (Quiet designationIn_append)

private theorem one_warmup (direction : Direction) : warmup direction (position direction) =
    (match direction with
      | .beaconToServer => (Ordinary .P).query (.inr (.beaconSend 0 payload))
      | .serverToBeacon => (Ordinary .P).query (.inr (.serverSend 1#u64 payload))) := by
  cases direction <;> simp [warmup, warmupCount, position, publicBeaconLoop, publicServerLoop]

/-- The actual one-send ordinary predecessor preserves the existing public designation in both traffic directions. -/
theorem warm_frame (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (serverKid : U64) (ledger : Ledger) (before : Native n) (previous : Unit) (direction : Direction)
    (result : ((Value × Ledger) × Native n) × Unit)
    (supported : result ∈ support (runFrom sharedTag hmac created owned bounds ledger (warmup direction (position direction)) before previous)) :
    PqxdhDeploymentTranscript.designateIn (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire)
      serverKid budget result.1.1.2.ledger.transcript (testHandle direction) =
    PqxdhDeploymentTranscript.designateIn (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire)
      serverKid budget ledger.ledger.transcript (testHandle direction) := by
  rw [one_warmup] at supported
  cases direction <;> rw [ordinary_step, support_map] at supported
  all_goals
    obtain ⟨inner, _called, same⟩ := supported
    cases same
    exact designationIn_append sharedTag hmac serverKid budget ledger.ledger.transcript _ (by exact True.intro) _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlWarm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlWarm.warm_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlWarm.warm_frame
