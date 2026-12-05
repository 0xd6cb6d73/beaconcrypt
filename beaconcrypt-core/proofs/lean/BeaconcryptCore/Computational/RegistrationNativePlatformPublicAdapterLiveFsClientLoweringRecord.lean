-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringHistoryView
/-! The original adaptive public ledger executes unchanged inside the private indexed client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
private theorem map_apply {State X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT State m X) (before : State) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before :=
  StateT.run_map project work before

variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)

open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty Origin)
local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Snapshot)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (recordOwner)

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView (viewSnapshot)

open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
local notation "Record" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) configuration created credential

open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (afterLow)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide (newObs)
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Trace (n := n) configuration created credential



open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger (clientLedger)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (scope)

/-- Public ordinary/test/fresh requests run the literal ledger program and preserve the same complete private client. -/
theorem record_client (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain)
    (before : Record × Bool)
    (held : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringHistory.Counted configuration created credential before.1.2) :
    (simulateQ (side setup checks rootImplementation)
      ((clientLedger setup.source.crypto created credential policy refused serverKid bounds (.inl query)).run
        (view configuration created credential before))).run
          (sideOf configuration created credential before) =
      (fun result => ((result.1, view configuration created credential result.2),
        sideOf configuration created credential result.2)) <$>
      (filtered configuration created credential correct policy serverKid bounds (.inl query)).run before := by
  have scope_eq : scope query (view configuration created credential before) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.scope configuration created credential query before.1 :=
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringHistory.scope_view configuration created credential
      query before.1 _ _ before.2 held
  have lowered := low_run configuration created credential correct (scope query (view configuration created credential before))
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      serverKid bounds .P query).run before.1.1) before.1.1 before.1.2 before.2
  have called := congrArg (Functor.map (fun result =>
    ((result.1.1.1, { result.1.2 with ledger := result.1.1.2 }), result.2))) lowered
  simp only [scope_eq] at called
  simp only [view] at scope_eq
  simpa only [clientLedger, map_apply, QueryImpl.mapStateTBase, QueryImpl.flattenStateT, StateT.run, StateT.mk, StateT.map,
    simulateQ_bind, simulateQ_pure, bind_pure_comp, simulateQ_map, StateT.run_map,
    Functor.map_map, filtered, RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
    view, sideOf, scope_eq] using called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.record_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.record_client

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.record_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringHistory.scope_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger]
