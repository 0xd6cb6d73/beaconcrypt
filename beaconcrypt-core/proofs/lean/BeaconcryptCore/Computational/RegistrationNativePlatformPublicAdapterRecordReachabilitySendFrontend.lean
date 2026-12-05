-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The full ordinary frontend keeps the existing Finish ledger when appending the original ordinary sends. These exact equations retain both native and platform poststates and identify the typed send loops after erasing only the write-only ledger. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core handler embed modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual serverLoop beaconLoop publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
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


/-- Actual typed execution of the original complete-ledger frontend from the incoming full state. -/
noncomputable def runFrom (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (work : OracleComp (Ordinary .P) A) (before : Native n) (previous : Unit) :
    ProbComp (((A × Ledger) × Native n) × Unit) :=
  ((simulateQ (implementation sharedTag hmac created owned)
    ((simulateQ (handler (taggedSetup sharedTag hmac).source.crypto wire created.server.server.metadata.sender bounds .P) work).run ledger)).run before).run previous

/-- The empty-ledger instance is exactly the original configured ordinary source run. -/
theorem run_ordinary (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (Ordinary .P) A) (before : Native n) (previous : Unit) :
    runFrom sharedTag hmac created owned bounds RegistrationNativeLedger.empty work before previous =
  (letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
   letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
   letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
   letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
   (RegistrationNativePlatformOrdinaryExperiment.run (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation created control owned
    (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
    (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame (Tagged sharedTag hmac).erased
    (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets) bounds .P
    (RegistrationNativePlatformPublicAdapterInterface.compile .P (simulateQ (modeEmbed .P) work)) before).run previous) := by
  simp only [RegistrationNativePlatformOrdinaryExperiment.run,
    ← RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.compiled]
  rfl

/-- A public continuation begins with exactly the predecessor's complete ledger and poststates. -/
theorem run_bind (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (work : OracleComp (Ordinary .P) A) (next : A → OracleComp (Ordinary .P) B)
    (before : Native n) (previous : Unit) :
    runFrom sharedTag hmac created owned bounds ledger (work >>= next) before previous = (do
      let prior ← runFrom sharedTag hmac created owned bounds ledger work before previous
      runFrom sharedTag hmac created owned bounds prior.1.1.2 (next prior.1.1.1) prior.1.2 prior.2) := by
  simp only [runFrom, simulateQ_bind, StateT.run_bind]

/-- Pure client return keeps the entire incoming ledger and native/platform state. -/
theorem run_pure (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (value : A) (before : Native n) (previous : Unit) :
    runFrom sharedTag hmac created owned bounds ledger (pure value) before previous = pure (((value, ledger), before), previous) := by
  simp only [runFrom, simulateQ_pure, StateT.run_pure]

/-- Erasing only the write-only ledger gives the exact actual flattened typed computation. -/
theorem run_typed (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (work : OracleComp (Ordinary .P) A) (before : Native n) (previous : Unit) :
    (fun result => (result.1.1.1, (result.1.2, result.2))) <$>
      runFrom sharedTag hmac created owned bounds ledger work before previous =
    (simulateQ (actual sharedTag hmac created owned)
      (RegistrationNativeRawAdapter.compile wire (simulateQ (core .P) work))).run (before, previous) := by
  have erased := RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.run
    (taggedSetup sharedTag hmac).source.crypto wire created.server.server.metadata.sender bounds .P
    (implementation sharedTag hmac created owned) work ledger before previous
  have flattened := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2)))) erased
  rw [Functor.map_map] at flattened
  have actualEq : actual (n := n) sharedTag hmac created owned = (implementation sharedTag hmac created owned).flattenStateT := rfl
  rw [actualEq, OracleComp.simulateQ_flattenStateT_run, bind_pure_comp]
  exact flattened

/-- Number of actual additional ordinary sends at the source's post-Finish offsets. -/
def sendCount : Direction → U64 → Nat
  | .beaconToServer, position => position.val
  | .serverToBeacon, position => position.val - 1

/-- The exact valid ordinary-position domain, including the last representable machine position. -/
def Valid (direction : Direction) (position : U64) : Prop :=
  match direction with
  | .beaconToServer => 1 ≤ position.val
  | .serverToBeacon => 2 ≤ position.val

/-- The fixed nonempty source payload is sent on peer1 or Beacon0 in the requested direction. -/
noncomputable def sends (direction : Direction) (position : U64) :
    OracleComp (Ordinary .P) (Option RawCtxSourceSend.Encrypted) :=
  match direction with
  | .beaconToServer => publicBeaconLoop 0 RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload (sendCount direction position)
  | .serverToBeacon => publicServerLoop 1#u64 RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload (sendCount direction position)

/-- The honest public client first completes its original registration and then sends at the requested ordinary position. -/
noncomputable def client (direction : Direction) (position : U64) (publication : RegistrationNativeExperiment.Public) :
    OracleComp (Ordinary .P) (Option RawCtxSourceSend.Encrypted) := do
  let completed ← RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.finishClient
    (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize publication.identity.ed25519)
    publication.mldsaPublic publication.serverKeyId
  match completed with
  | none => pure none
  | some _ => sends direction position

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.run_ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.run_ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.run_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.run_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.run_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.run_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.run_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.run_typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.sendCount' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.sendCount

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.sends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.sends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.client
