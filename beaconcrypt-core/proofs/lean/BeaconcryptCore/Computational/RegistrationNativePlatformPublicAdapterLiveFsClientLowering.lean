-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringDisclosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringStart
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopSource
/-! The complete original adaptive ledger/read program moves into the actual private indexed client, preserving its full decision state and projecting only write-only private KEM receipts. -/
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


open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger (clientLedger)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize (normalizeSide projectedSide)
local notation "ModelSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) PqxdhDeploymentInterface.Mode.P

/-- Every actual source query has the exact executable client simulation at the same projected state. -/
theorem query_projection (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (unreached : Unreached configuration created credential policy refused)
    (query : (ModelSpec).Domain) (before : Record × Bool) (held : Inv configuration created credential before) :
    Prod.map id (viewSide configuration created credential) <$>
      (filtered configuration created credential correct policy serverKid bounds query).run before =
      (((projectedSide configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)).mapStateTBase
        (clientLedger setup.source.crypto created credential policy refused serverKid bounds)).flattenStateT query).run
          (viewSide configuration created credential before) := by
  cases query with
  | inl query =>
    have called := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2))))
      (record_normalized configuration created credential correct policy refused serverKid bounds query before held.2).symm
    simpa only [viewSide, QueryImpl.flattenStateT_mapStateTBase_apply_run, Functor.map_map, Prod.map_def, id_eq] using called
  | inr request =>
    have called := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2))))
      (read_normalized configuration created credential correct policy refused serverKid bounds unreached request before held).symm
    simpa only [viewSide, QueryImpl.flattenStateT_mapStateTBase_apply_run, Functor.map_map, Prod.map_def, id_eq,
      clientLedger] using called

/-- The complete reply-dependent source program equals the private indexed client from its actual maintained state. -/
theorem moves_projected {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (unreached : Unreached configuration created credential policy refused)
    (work : OracleComp (ModelSpec) Value) (before : Record × Bool) (held : Inv configuration created credential before) :
    Prod.map id (viewSide configuration created credential) <$>
      (simulateQ (filtered configuration created credential correct policy serverKid bounds) work).run before =
      (simulateQ ((projectedSide configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)).mapStateTBase
        (clientLedger setup.source.crypto created credential policy refused serverKid bounds)).flattenStateT work).run
          (viewSide configuration created credential before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' _ _ (Inv configuration created credential)
    (viewSide configuration created credential)
    (fun query current prior actual called => inv_step configuration created credential correct policy serverKid bounds query current prior actual called)
    (fun query current prior => query_projection configuration created credential correct policy refused serverKid bounds unreached query current prior)
    work before held

/-- The original complete program moves into the genuine indexed backend with only private pool receipts normalized. -/
theorem moves_in {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (policy : Policy n source) (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (unreached : Unreached configuration created credential policy refused)
    (work : OracleComp (ModelSpec) Value) (before : Record × Bool) (held : Inv configuration created credential before) :
    (fun result => ((result.1, view configuration created credential result.2),
      normalizeSide (sideOf configuration created credential result.2))) <$>
      (simulateQ (filtered configuration created credential correct policy serverKid bounds) work).run before =
    Prod.map id normalizeSide <$>
      (simulateQ (side setup checks rootImplementation)
        ((simulateQ (clientLedger setup.source.crypto created credential policy refused serverKid bounds) work).run
          (view configuration created credential before))).run (sideOf configuration created credential before) := by
  have moved := congrArg (Functor.map (fun result => ((result.1, result.2.1), result.2.2)))
    (moves_projected configuration created credential correct policy refused serverKid bounds unreached work before held)
  have unflattened := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
    (projectedSide configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
    (clientLedger setup.source.crypto created credential policy refused serverKid bounds) work
    (view configuration created credential before) (normalizeSide (sideOf configuration created credential before))
  have normalized := RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_program configuration created credential
    (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
    ((simulateQ (clientLedger setup.source.crypto created credential policy refused serverKid bounds) work).run
      (view configuration created credential before)) (sideOf configuration created credential before)
  simp only [viewSide, Functor.map_map, Prod.map_def, id_eq] at moved
  exact moved.trans (unflattened.symm.trans normalized.symm)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.query_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.query_projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.moves_projected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.moves_projected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.moves_in' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.moves_in

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.query_projection includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.record_normalized, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.read_normalized]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.moves_projected includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.inv_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.query_projection]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.moves_in includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLowering.moves_projected,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadNormalize.side_program]
