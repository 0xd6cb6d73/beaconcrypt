-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The literal original stateful source frontend carries its already reached ledger and physical logged carrier through each client bind. Its forward native projection preserves the actual middle states for honest callback receipts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun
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



private abbrev Full := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P

/-- Original full-mode source execution from the actual incoming ledger and physical logged carrier. -/
noncomputable def runFrom (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (work : OracleComp Full A) (before : Base (n := n) sharedTag hmac created owned) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  (simulateQ (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (Tagged sharedTag hmac) created owned)
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler
      (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire)
      created.server.server.metadata.sender bounds .P) work).run ledger)).run before

/-- Each client continuation begins at the actual preceding complete ledger, typed audit, physical state and source tape. -/
theorem run_bind (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (work : OracleComp Full A) (next : A → OracleComp Full B)
    (before : Base (n := n) sharedTag hmac created owned) :
    runFrom sharedTag hmac created owned bounds ledger (work >>= next) before = (do
      let prior ← runFrom sharedTag hmac created owned bounds ledger work before
      runFrom sharedTag hmac created owned bounds prior.1.2 (next prior.1.1) prior.2) := by
  simp only [runFrom, simulateQ_bind, StateT.run_bind]

/-- A pure client return leaves its same actual physical carrier, tape and complete ledger intact. -/
theorem run_pure (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (value : A) (before : Base (n := n) sharedTag hmac created owned) :
    runFrom sharedTag hmac created owned bounds ledger (pure value) before = pure ((value, ledger), before) := by
  simp only [runFrom, simulateQ_pure, StateT.run_pure]

/-- Forward projection of this same supported source computation gives the complete original native runner from the actual incoming state and ledger. -/
theorem run_native (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (work : OracleComp Full A) (before : Base (n := n) sharedTag hmac created owned) :
    (fun result => ((result.1, result.2.1.1.1.1), result.2.1.1.1.2)) <$>
      runFrom sharedTag hmac created owned bounds ledger work before =
    RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.runFrom
      sharedTag hmac created owned bounds ledger work before.1.1.1.1 before.1.1.1.2 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  have audit := RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedFrontend.logged_frontend
    sharedTag hmac created owned created.server.server.metadata.sender bounds ledger work before
  have dropped := congrArg (Functor.map (Prod.map id Prod.fst)) audit
  have native := RegistrationNativePlatformPublicAdapterTypedAudit.native_program
    (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual sharedTag hmac created owned)
    (RegistrationNativePlatformPublicAdapterAuditModel.failure owned)
    ((simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.handler
      (taggedSetup sharedTag hmac).source.crypto created.server.server.metadata.sender bounds) work).run ledger) before.1.1
  have full := dropped.trans native
  have unpacked := congrArg (Functor.map (fun result => ((result.1, result.2.1), result.2.2))) full
  have actualEq : RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual (n := n) sharedTag hmac created owned =
      (implementation sharedTag hmac created owned).flattenStateT := rfl
  rw [actualEq, OracleComp.simulateQ_flattenStateT_run, bind_pure_comp] at unpacked
  have identity : (fun result : (((A × Ledger) × Native n) × Unit) => ((result.1.1, result.1.2), result.2)) = id := by
    funext result
    rcases result with ⟨⟨value, state⟩, platform⟩
    rfl
  simpa only [Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta, identity, id_map, runFrom,
    RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.runFrom] using unpacked

/-- Ordinary prefixes project forward to the accepted original sender runner with the same incoming ledger and source poststates. -/
theorem run_ordinary_native (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (work : OracleComp (Ordinary .P) A) (before : Base (n := n) sharedTag hmac created owned) :
    (fun result => ((result.1, result.2.1.1.1.1), result.2.1.1.1.2)) <$>
      runFrom sharedTag hmac created owned bounds ledger (simulateQ (modeEmbed .P) work) before =
    RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom
      sharedTag hmac created owned bounds ledger work before.1.1.1.1 before.1.1.1.2 := by
  rw [run_native, RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.run_ordinary]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.runFrom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.run_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.run_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.run_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.run_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.run_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.run_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.run_ordinary_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedRun.run_ordinary_native
