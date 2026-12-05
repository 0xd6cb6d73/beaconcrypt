-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! Supported actual logged client cuts project forward to their own native callback receipts. The honest Build prefix is tied to its actual startup state and complete reached source carrier, never selected from an endpoint marginal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix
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




open RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun (runFrom run_native run_ordinary_native)
private abbrev Full := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P

/-- Every supported actual logged full-mode cut supplies its own supported original native run with the same complete ledger and state. -/
theorem native_support (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (work : OracleComp Full A) (before : Base (n := n) sharedTag hmac created owned)
    (result : (A × Ledger) × Base (n := n) sharedTag hmac created owned)
    (supported : result ∈ support (runFrom sharedTag hmac created owned bounds ledger work before)) :
    ((result.1, result.2.1.1.1.1), result.2.1.1.1.2) ∈ support
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.runFrom sharedTag hmac created owned bounds
        ledger work before.1.1.1.1 before.1.1.1.2) := by
  rw [← run_native, support_map]
  exact ⟨result, supported, rfl⟩

/-- Ordinary prefixes retain that same supported actual native cut without resetting their reached ledger. -/
theorem ordinary_support (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (work : OracleComp (Ordinary .P) A) (before : Base (n := n) sharedTag hmac created owned)
    (result : (A × Ledger) × Base (n := n) sharedTag hmac created owned)
    (supported : result ∈ support (runFrom sharedTag hmac created owned bounds ledger (simulateQ (modeEmbed .P) work) before)) :
    ((result.1, result.2.1.1.1.1), result.2.1.1.1.2) ∈ support
      (RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom sharedTag hmac created owned bounds
        ledger work before.1.1.1.1 before.1.1.1.2) := by
  rw [← run_ordinary_native, support_map]
  exact ⟨result, supported, rfl⟩

/-- The actual source Build prefix has the accepted honest-prefix support at its own projected cut; the initial-state identity is local to the physical startup constructor. -/
theorem build_prefix (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (started : some initial ∈ support (RegistrationNativeExperiment.start (taggedSetup sharedTag hmac) control
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.ensureInit 0 0#u64))
    (before : Base (n := n) sharedTag hmac initial.created initial.credential)
    (atStart : before.1.1.1 = (initial.state, ()))
    (result : (Option PqxdhServerRegistrationPublication.Response × Ledger) × Base (n := n) sharedTag hmac initial.created initial.credential)
    (supported : result ∈ support (runFrom sharedTag hmac initial.created initial.credential bounds RegistrationNativeLedger.empty
      (simulateQ (modeEmbed .P) (RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.prefixClient
        (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize initial.public.identity.ed25519)
        initial.public.mldsaPublic initial.public.serverKeyId)) before)) :
    some (initial.created, ((result.1, result.2.1.1.1.1), result.2.1.1.1.2)) ∈ support
      (RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken.createdOutcomes (n := n) sharedTag hmac bounds) := by
  have native := ordinary_support sharedTag hmac initial.created initial.credential bounds RegistrationNativeLedger.empty _ before result supported
  have state := congrArg Prod.fst atStart
  have platform := congrArg Prod.snd atStart
  rw [state, platform] at native
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix.created_run]
  simp only [mem_support_bind_iff]
  refine ⟨some initial, started, ?_⟩
  simp only [mem_support_bind_iff, mem_support_pure_iff]
  exact ⟨_, native, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.native_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.native_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.ordinary_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.ordinary_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.build_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedPrefix.build_prefix
