-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestSourceReach
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The original high mode-P fixture keeps its original Test and ledger while the read-free source model projects forward only its chronological disclosure clock. The retained logged carrier is exactly the source client used by the same-cut reachability proof. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProfileProjection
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





/-- Forgetting only the read clock from an actually read-free high run retains its same original source carrier and source-operation tape. -/
theorem no_reads (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : Base (n := n) sharedTag hmac created owned)
    (history : RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (fun result => (result.1, result.2.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler (Tagged sharedTag hmac) created owned)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.embed RegistrationNativePlatformPublicAdapterLowSpec.Spec) work)).run (before, history) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (Tagged sharedTag hmac) created owned) work).run before := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  rw [← QueryImpl.simulateQ_compose]
  change Prod.map id Prod.fst <$> _ = _
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq
  intro query current
  simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterLiveDisclosure.embed,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler,
    StateT.run, Functor.map_map, Prod.map_def, id_eq]
  exact id_map _

/-- The named high fixture's original complete ledger program projects forward to the exact same original source client with its actual Test, without resetting any continuation ledger. -/
theorem source_client (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public)
    (serverKid : U64) (before : Base (n := n) sharedTag hmac created owned)
    (history : RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (fun result => (result.1, result.2.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedModel.handler (Tagged sharedTag hmac) created owned)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program (taggedSetup sharedTag hmac).source.crypto
          (RegistrationNativeWire.ledgerCodec wire) serverKid bounds .P
          (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.controlAdversary direction position publication))).run (before, history) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (Tagged sharedTag hmac) created owned)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler
          (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire) serverKid bounds .P)
          (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client direction position publication)).run RegistrationNativeLedger.empty)).run before := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityTest.controlAdversary,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program_no_disclosure, no_reads,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.original_program]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProfileProjection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProfileProjection.no_reads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProfileProjection.no_reads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProfileProjection.source_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestProfileProjection.source_client
