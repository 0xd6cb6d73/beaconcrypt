-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringSourceStep
/-! Arbitrary adaptive lower programs preserve the full private client and actual root-aware backend. -/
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


noncomputable def lowerView (ledger : RegistrationNativeLedger.State) (flag : Bool) (before : Trace) :=
  (view configuration created credential ((ledger, before), flag),
    sideOf configuration created credential ((ledger, before), flag))

/-- One literal source step runs the executable low client under the actual indexed service. -/
theorem low_query (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (ledger : RegistrationNativeLedger.State) (before : Trace) (flag : Bool) :
    Prod.map id (lowerView configuration created credential ledger flag) <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
        configuration created credential correct currentScope query).run before =
      (((side setup checks rootImplementation).mapStateTBase
        (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow currentScope)).flattenStateT query).run
          (lowerView configuration created credential ledger flag before) := by
  have called := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2))))
    (low_client configuration created credential correct currentScope query ledger before flag).symm
  simpa only [lowerView, QueryImpl.flattenStateT_mapStateTBase_apply_run, Functor.map_map,
    Prod.map_def, id_eq] using called

/-- Every reply-dependent inner program has the same reply, roots, snapshot list, history and backend. -/
theorem low_program {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (ledger : RegistrationNativeLedger.State) (before : Trace) (flag : Bool) :
    Prod.map id (lowerView configuration created credential ledger flag) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
        configuration created credential correct currentScope) work).run before =
      (simulateQ ((side setup checks rootImplementation).mapStateTBase
        (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow currentScope)).flattenStateT work).run
          (lowerView configuration created credential ledger flag before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _
    (lowerView configuration created credential ledger flag)
    (fun query current => low_query configuration created credential correct currentScope query ledger current flag) work before

/-- The same adaptive program can be run in the unflattened executable client under the actual backend. -/
theorem low_run {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (ledger : RegistrationNativeLedger.State) (before : Trace) (flag : Bool) :
    (simulateQ (side setup checks rootImplementation)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow currentScope) work).run
        (view configuration created credential ((ledger, before), flag)))).run
          (sideOf configuration created credential ((ledger, before), flag)) =
      (fun result => ((result.1, view configuration created credential ((ledger, result.2), flag)),
        sideOf configuration created credential ((ledger, result.2), flag))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
        configuration created credential correct currentScope) work).run before := by
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  have coupled := low_program configuration created credential correct currentScope work ledger before flag
  simp only [lowerView] at coupled
  rw [← coupled]
  simp only [Functor.map_map, Prod.map_def, lowerView, id_eq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.lowerView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.lowerView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_query,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_run includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.low_program]
