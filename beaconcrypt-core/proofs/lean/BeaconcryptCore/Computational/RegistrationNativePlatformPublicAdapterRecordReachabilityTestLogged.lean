-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The strong fixture observer keeps the actual source-operation tape jointly with the maintained SDK carrier. Forward erasure projects that same supported outcome to the audited native state; no compatible source state is selected. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged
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

/-- The tagged control instantiates the full logged high source bridge, retaining the actual ledger, operation tape, objects/backend and disclosure history. -/
theorem logged_source (sharedTag : RootOutput) (hmac : HmacSha512)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (high : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := control) (KemSK := Unit) .P) A)
    (decision : RegistrationNativeExperiment.Public →
      RustM ((A × Ledger) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects Unit) ×
        (RegistrationNativePlatformSdkReification.Backend n Unit ×
          ((Unit × RegistrationNativePlatformPublicAdapterSourceEvents.Log n Unit Unit Unit) ×
            RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit)) → Bool) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution.commonModeProfile (n := n)
      (Tagged sharedTag hmac) objects ensureInit (serverEd hmac) 0 0#u64 () bounds .P high decision =
    RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n)
      (Tagged sharedTag hmac) 0 0#u64 () bounds .P high decision :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution.common_mode_source
    (n := n) (Tagged sharedTag hmac) objects ensureInit (serverEd hmac) 0 0#u64 () bounds .P high decision

/-- The actual source tape/carrier result projects forward to its exact audited native result, retaining the original logged result as the witness before projection. -/
theorem logged_audit (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : Base (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (fun result => (result.1, result.2.1.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (Tagged sharedTag hmac) created owned) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterAuditLowModel.model (Tagged sharedTag hmac) created owned) work).run before.1.1 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  let privateState := RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) (Tagged sharedTag hmac) created owned
  have outer := RegistrationNativePlatformPublicAdapterLoggedJoint.program_erase
    (Tagged sharedTag hmac) created owned work before
  have inner := RegistrationNativePlatformExtractedSdkPublic.program privateState
    (RegistrationNativePlatformPublicAdapterAuditLowModel.model (Tagged sharedTag hmac) created owned)
    (RegistrationNativePlatformPublicAdapterDispatcher.calls (Tagged sharedTag hmac) created owned) work before.1
  have projected := congrArg (Functor.map (Prod.map id (RegistrationNativePlatformExtractedSdkPublic.project privateState))) outer
  simpa only [Functor.map_map, Prod.map_def, id_eq,
    RegistrationNativePlatformExtractedSdkPublic.project] using projected.trans inner

/-- The actual extracted typed control is the accepted packed ordinary runtime by its source per-primitive contracts, retaining every native/platform poststate. -/
theorem typed_actual (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    RegistrationNativePlatformPublicAdapterAuditModel.typed (n := n) (Tagged sharedTag hmac) created owned =
      RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual sharedTag hmac created owned := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  funext query
  unfold RegistrationNativePlatformPublicAdapterAuditModel.typed RegistrationNativePlatformPublicAdapterRawModel.typed
  rw [RegistrationNativePlatformExtractedExperiment.handler_source
    (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation created control owned
    (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
    (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame
    (Tagged sharedTag hmac).erased (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets)
    (Tagged sharedTag hmac).sealLength (Tagged sharedTag hmac).openLength
    (Tagged sharedTag hmac).converted (Tagged sharedTag hmac).edFunctional]
  rfl

/-- The same logged source result projects to the complete original native full-mode program, including its original Test bit/send and every native/platform poststate. -/
theorem logged_native (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P) A)
    (before : Base (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (fun result => (result.1, result.2.1.1.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (Tagged sharedTag hmac) created owned)
        (RegistrationNativePlatformPublicAdapterLedgerCompile.program (taggedSetup sharedTag hmac).source.crypto
          (RegistrationNativeWire.ledgerCodec wire) serverKid bounds .P work)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual sharedTag hmac created owned)
        (RegistrationNativeFullCompiler.compile (taggedSetup sharedTag hmac).source.crypto wire serverKid bounds .P
          (RegistrationNativePlatformPublicAdapterInterface.compile .P work))).run before.1.1.1 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  have erased := logged_audit sharedTag hmac created owned
    (RegistrationNativePlatformPublicAdapterLedgerCompile.program (taggedSetup sharedTag hmac).source.crypto
      (RegistrationNativeWire.ledgerCodec wire) serverKid bounds .P work) before
  have dropped := congrArg (Functor.map (Prod.map id Prod.fst)) erased
  have native := RegistrationNativePlatformPublicAdapterFullProgram.program (Tagged sharedTag hmac)
    created owned serverKid bounds .P work before.1.1
  have full := dropped.trans native
  rw [RegistrationNativePlatformPackedState.simulate_pack] at full
  rw [← typed_actual sharedTag hmac created owned]
  unfold RegistrationNativePlatformPublicAdapterAuditModel.typed
  simpa only [Functor.map_map, Prod.map_def, id_eq] using full

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.logged_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.logged_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.logged_audit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.logged_audit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.typed_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.typed_actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.logged_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.logged_native
