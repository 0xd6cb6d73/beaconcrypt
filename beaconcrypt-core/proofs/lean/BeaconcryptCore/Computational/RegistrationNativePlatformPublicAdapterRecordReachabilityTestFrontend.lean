-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The full original mode-P frontend retains the actual Test bit, new send and complete ledger. Ordinary registration and warm-up callbacks embed exactly into the accepted sender runner; the high read-free profile is related to the original configured full-mode source program. -/open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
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


private abbrev Full := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P

/-- The original full-mode secrecy handler lowered to the actual typed source parser, with no Test replaced or removed. -/
noncomputable def handler (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) :
    QueryImpl Full (StateT Ledger (OracleComp RegistrationNativeRawAdapter.TypedSpec)) :=
  (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.lower wire).mapStateTBase
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
      (RegistrationNativeWire.ledgerCodec wire) serverKid bounds .P)

/-- Empty-ledger compilation is exactly the unchanged full native compiler, including its Test and fresh-message branches. -/
theorem compiled (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp Full A) :
    (simulateQ (handler crypto serverKid bounds) work).run RegistrationNativeLedger.empty =
      RegistrationNativeFullCompiler.compile crypto wire serverKid bounds .P
        (RegistrationNativePlatformPublicAdapterInterface.compile .P work) := by
  rw [handler, ← QueryImpl.simulateQ_mapStateTBase_run,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.original_program]
  exact RegistrationNativePlatformPublicAdapterLedgerCompile.program_typed crypto wire serverKid bounds .P work

/-- The actual full-mode source execution retains the incoming complete ledger and every native/platform poststate. -/
noncomputable def runFrom (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (work : OracleComp Full A) (before : Native n) (previous : Unit) :
    ProbComp (((A × Ledger) × Native n) × Unit) :=
  ((simulateQ (implementation sharedTag hmac created owned)
    ((simulateQ (handler (taggedSetup sharedTag hmac).source.crypto created.server.server.metadata.sender bounds) work).run ledger)).run before).run previous

/-- Full-mode bind starts each continuation with the actual preceding ledger and source poststates. -/
theorem run_bind (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (work : OracleComp Full A) (next : A → OracleComp Full B)
    (before : Native n) (previous : Unit) :
    runFrom sharedTag hmac created owned bounds ledger (work >>= next) before previous = (do
      let prior ← runFrom sharedTag hmac created owned bounds ledger work before previous
      runFrom sharedTag hmac created owned bounds prior.1.1.2 (next prior.1.1.1) prior.1.2 prior.2) := by
  simp only [runFrom, simulateQ_bind, StateT.run_bind]

/-- A pure return keeps the complete incoming ledger and source state. -/
theorem run_pure (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (value : A) (before : Native n) (previous : Unit) :
    runFrom sharedTag hmac created owned bounds ledger (pure value) before previous = pure (((value, ledger), before), previous) := by
  simp only [runFrom, simulateQ_pure, StateT.run_pure]

/-- An embedded ordinary client has exactly the accepted sender runner on the same incoming ledger and source state. -/
theorem run_ordinary (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (work : OracleComp (Ordinary .P) A) (before : Native n) (previous : Unit) :
    runFrom sharedTag hmac created owned bounds ledger (simulateQ (modeEmbed .P) work) before previous =
      RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom
        sharedTag hmac created owned bounds ledger work before previous := by
  have same : handler (taggedSetup sharedTag hmac).source.crypto created.server.server.metadata.sender bounds ∘ₛ modeEmbed .P =
      RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.handler
        (taggedSetup sharedTag hmac).source.crypto wire created.server.server.metadata.sender bounds .P := by
    funext query ledger
    simp only [QueryImpl.apply_compose, modeEmbed, simulateQ_spec_query, handler,
      RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.handler]
    rfl
  simp only [runFrom, RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom,
    ← QueryImpl.simulateQ_compose, same]

/-- The named high profile retains the entire original full-mode source client and its complete-ledger observation. -/
theorem source_full (sharedTag : RootOutput) (hmac : HmacSha512) (identityIndex : Nat) (identifier : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (client : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) A) (decision : A × Ledger → Bool) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged sharedTag hmac)
      identityIndex identifier () bounds mode (fun publication => simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed (source := control) (KemSK := Unit) mode) (client publication))
      (fun publication output => (RegistrationNativePlatformPublicAdapterExecution.observe (fun _ value _ => decision value) publication
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1) =
    RegistrationNativePlatformOrdinaryExperiment.profile (n := n)
      (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
      RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation control
      ensureInit identityIndex identifier
      (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
      (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame (Tagged sharedTag hmac).erased
      (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets) bounds mode
      (fun publication => RegistrationNativePlatformPublicAdapterInterface.compile mode (client publication))
      (fun result => decision (result.1, result.2.1)) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile_no_disclosure (n := n) (Tagged sharedTag hmac)
      identityIndex identifier () bounds mode client
      (fun _ value _ => decision value)).trans
  ((RegistrationNativePlatformPublicAdapterExecution.profile_ledger (n := n) (Tagged sharedTag hmac)
      identityIndex identifier () bounds mode client
      (fun result => decision result.1)).trans
  ((RegistrationNativePlatformPublicAdapterLedgerExecution.profile_source (n := n) (Tagged sharedTag hmac)
      objects ensureInit (serverEd hmac) identityIndex identifier () bounds mode client
      (fun result => decision result.1) (fun result => decision (result.1, result.2.1)) (fun _ _ _ _ _ => rfl)).trans
  (RegistrationNativePlatformExtractedExperiment.profile_source
      (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
      RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation control
      ensureInit identityIndex identifier
      (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
      (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame (Tagged sharedTag hmac).erased
      (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
      (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets) bounds mode
      (fun publication => RegistrationNativePlatformPublicAdapterInterface.compile mode (client publication))
      (fun result => decision (result.1, result.2.1)) (Tagged sharedTag hmac).sealLength (Tagged sharedTag hmac).openLength (Tagged sharedTag hmac).converted (Tagged sharedTag hmac).edFunctional)))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.runFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.runFrom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.run_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.run_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.run_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.run_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.run_ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.run_ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.source_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.source_full
