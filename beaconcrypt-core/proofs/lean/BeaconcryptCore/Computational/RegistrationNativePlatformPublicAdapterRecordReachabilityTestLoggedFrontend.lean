-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The same logged source computation retains its complete typed audit across public client continuations with an already reached incoming ledger. This forward projection permits exact honest callback cuts without selecting a compatible past execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedFrontend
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


/-- Arbitrary incoming full ledgers and the exact same actual typed callback journal are retained at every original public client cut. -/
theorem logged_frontend (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (ledger : Ledger)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P) A)
    (before : Base (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (fun result => (result.1, result.2.1.1)) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLoggedJoint.handler (Tagged sharedTag hmac) created owned)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler
          (taggedSetup sharedTag hmac).source.crypto (RegistrationNativeWire.ledgerCodec wire) serverKid bounds .P) work).run ledger)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterTypedAudit.handler
        (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.actual sharedTag hmac created owned)
        (RegistrationNativePlatformPublicAdapterAuditModel.failure owned))
        ((simulateQ (RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.handler
          (taggedSetup sharedTag hmac).source.crypto serverKid bounds) work).run ledger)).run before.1.1 := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  refine (RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.logged_audit
    sharedTag hmac created owned _ before).trans ?_
  rw [RegistrationNativePlatformPublicAdapterAuditLowModel.raw_program]
  unfold RegistrationNativePlatformPublicAdapterAuditModel.raw RegistrationNativeRawAdapter.handler
  have adapterEq : RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire =
      RegistrationNativeRawAdapter.adapter wire := by
    funext query
    cases query with
    | inl coin => rfl
    | inr command => cases command <;> rfl
  rw [QueryImpl.simulateQ_compose, adapterEq]
  rw [← RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.typed_actual sharedTag hmac created owned]
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend.handler,
    ← QueryImpl.simulateQ_mapStateTBase_run, RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.lower,
    QueryImpl.simulateQ_compose]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedFrontend.logged_frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestLoggedFrontend.logged_frontend
