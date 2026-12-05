-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceSteps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep
/-! Registration-root stability of the root/test-instrumented record handler of the control (S6 of the live forward-secrecy non-vacuity controls). The recorded root origin of every record owner is read from the private source-stage tape (`LineageShadow.scan`). A lower source callback other than Build or Finish leaves that root table unchanged (`LineageQuietStep.roots_step`). An original public send query lowers only to such callbacks, so one instrumented public send keeps the root table, and so does every live read. Statements hold for every HMAC and every shared tag. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary modeEmbed)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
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
  RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup


private abbrev Base (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (Tagged sharedTag hmac) created owned
private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request
private abbrev Full := RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P
private abbrev RootState (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) (Tagged sharedTag hmac) created owned
private abbrev TraceState (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.State (n := n) (Tagged sharedTag hmac) created owned
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave (keep_of_allowed)

/-- A public send command of the control's public interface. -/
def SendCommand : RegistrationNativePlatformPublicAdapterInterface.Command → Prop
  | .beaconSend _ _ | .serverSend _ _ => True
  | _ => False

/-- The lowering of a native send command issues only non-registration callbacks. -/
theorem lower_quiet (command : RegistrationNativePlatformPublicAdapterInterface.Command) (send : SendCommand command) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterLedgerCompile.lower
      (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command))) RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet := by
  cases command <;> simp only [SendCommand] at send <;>
    simp only [RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
      RegistrationNativePlatformPublicAdapterLedgerCompile.lower] <;>
    split <;> simp [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet]

/-- An original public send query lowers through the ledger compiler only to non-registration callbacks. -/
theorem lowered_quiet {Reader Response : Type} (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (send : SendCommand command) (ledger : Ledger) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds .P
      (.inl (.inr command))).run ledger) RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper, QueryImpl.apply_compose,
    RegistrationNativePlatformPublicAdapterInterface.modeAdapter, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterInterface.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
    RegistrationNativeInterface.observeFull, simulateQ_bind, simulateQ_pure, QueryImpl.mapStateTBase,
    RegistrationNativeLedger.handler, StateT.run_bind, StateT.run_mk, StateT.run_pure]
  refine allQueriesSatisfy_bind ?_ (fun _ => allQueriesSatisfy_pure _ _)
  simp only [StateT.run, map_eq_bind_pure_comp]
  exact allQueriesSatisfy_bind (lower_quiet command send) (fun _ => allQueriesSatisfy_pure _ _)

/-- One instrumented lower source callback other than Build or Finish keeps the recorded root table of the source-stage tape. -/
theorem source_roots (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet query)
    (before : TraceState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep (Tagged sharedTag hmac) created owned
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac) scope query).run before),
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan result.2.1.1.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots = (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.1.1.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro result supported
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep, RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep, StateT.run,
    support_map, Set.mem_image] at supported
  obtain ⟨_, ⟨⟨reply, after⟩, called, rfl⟩, rfl⟩ := supported
  have logged := (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support (Tagged sharedTag hmac) created owned
    (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac) query before.1.1 after reply
    called).1
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.roots_step (Tagged sharedTag hmac) created owned
    query quiet before.1.1.1 after.1 reply RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty logged

/-- One instrumented original public send query keeps the recorded root table of the source-stage tape. -/
theorem send_roots (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (command : RegistrationNativePlatformPublicAdapterInterface.Command) (send : SendCommand command)
    (before : RootState (n := n) sharedTag hmac created owned) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler (Tagged sharedTag hmac)
      created owned (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      serverKid bounds .P (.inl (.inl (.inr command)))).run before),
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan result.2.2.1.1.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots = (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.2.1.1.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro result supported
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler, QueryImpl.flattenStateT,
    QueryImpl.mapStateTBase, StateT.run, StateT.mk, support_map, Set.mem_image] at supported
  obtain ⟨⟨⟨reply, ledger⟩, trace⟩, reached, rfl⟩ := supported
  have kept := keep_of_allowed
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep (Tagged sharedTag hmac) created owned
      (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.root_correct sharedTag hmac)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope (Tagged sharedTag hmac) created owned
        (.inl (.inr command)) before))
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietStep.Quiet
    (fun current => (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan current.1.1.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots = (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.scan before.2.1.1.1.2 RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.empty).roots)
    (fun query quiet current held next called =>
      (source_roots sharedTag hmac created owned _ query quiet current next called).trans held)
    _ (lowered_quiet _ _ serverKid bounds command send before.1) before.2 rfl _ reached
  exact kept

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots.SendCommand' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots.SendCommand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots.lower_quiet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots.lower_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots.lowered_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots.lowered_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots.source_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots.source_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots.send_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRepliesRoots.send_roots
