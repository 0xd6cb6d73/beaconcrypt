-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformBeaconMaterialBills
/-! The actual initial Beacon completion keeps its native public-hash bill across known, nonselected and selected branches. Selected opening belongs to its separate raw-attempt ledger. Literal abort and assigned-ID installation add no public hash, including every refusal and failure branch. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash
open PqxdhRecordLiftInterface (EnvEffects Slot effectKind)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash (StageHash)
open AdaptiveCtxDynamicKnownBounds (HashRoute)
variable {n : Nat} {Auxiliary A : Type} {source : RegistrationNativeMldsa.Source}

/-- The actual shared-cache environment route forwards each genuine native public hash once. -/
theorem environment (work : OracleComp (EnvEffects n) A) (budget : Nat)
    (bounded : work.IsQueryBoundP (fun query => effectKind query = .hash) budget) :
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment work).IsQueryBoundP StageHash budget := by
  apply RawCtxSourceOpen.simulate_bound _ (fun query => effectKind query = .hash) _ work budget bounded
  intro query
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment,
    RegistrationNativePlatformNativeBuildBills.effectCost] using
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.effects (.inl query)

/-- Full actual known material opening, publication and owner installation have their original two-hash allowance. -/
theorem chosen (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (choice : RegistrationNativePairedChoice.Choice n) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer
      RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment owner ready choice).run current).run env).IsQueryBoundP StageHash 2 := by
  apply environment
  simpa [RegistrationNativePlatformBeaconMaterialBills.recordBill, RegistrationNativePublicationCosts.hashCost,
    RegistrationNativeCreateCosts.administrativeCost] using
    RegistrationNativePlatformBeaconMaterialBills.program_bound crypto writer owner current ready choice env .hash

/-- A selected initial opening issues its actual raw attempt and no explicit public hash request. -/
theorem opening (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (nonce : CtxRomAuth.CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed).IsQueryBoundP HashRoute 0 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client
  split
  · split
    · exact isQueryBoundP_pure _ _ _
    · simp [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.rawCall,
        isQueryBoundP_map_iff, isQueryBoundP_query_iff, HashRoute, AdaptiveCtxQueryBounds.SourceHash]
  · exact isQueryBoundP_pure _ _ _

private theorem administrative (query : (EnvEffects n).Domain) (unhashed : effectKind query ≠ .hash) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment query).IsQueryBoundP StageHash 0 := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment,
    RegistrationNativePlatformNativeBuildBills.effectCost, ite_eq_right unhashed] using
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageHash.effects (.inl query)

private theorem abort (owner current : SelectedOwner source) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformBeaconMaterialFrontend.abort
      RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment owner).run current).run env).IsQueryBoundP (StageHash (n := n)) 0 := by
  simpa only [RegistrationNativePlatformBeaconMaterialFrontend.abort, StateT.run_bind, StateT.run_lift,
    StateT.run_pure, bind_pure_comp, StateT.run_map, Functor.map_map, isQueryBoundP_map_iff] using
    administrative (.inr (.advanceOwner owner.worldOwner .aborted)) (by simp [effectKind])

private theorem after (owner current : SelectedOwner source) (result : RustM RegistrationNativePairedBeaconService.Result) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformBeaconMaterialFrontend.after
      RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment owner result).run current).run env).IsQueryBoundP (StageHash (n := n)) 0 := by
  cases result with
  | fail error | div =>
    simpa only [RegistrationNativePlatformBeaconMaterialFrontend.after, seqRight_eq_bind, StateT.run_bind,
      StateT.run_pure, bind_pure_comp, StateT.run_map, Functor.map_map, isQueryBoundP_map_iff] using abort owner current env
  | ok result => cases result with
    | Err aborted =>
      simpa only [RegistrationNativePlatformBeaconMaterialFrontend.after, seqRight_eq_bind, StateT.run_bind,
        StateT.run_pure, bind_pure_comp, StateT.run_map, Functor.map_map, isQueryBoundP_map_iff] using abort owner current env
    | Ok completed => trivial

private theorem install_only (owner : Nat) (kernel : registration.CompletedBeacon → PqxdhRecordLiftInterface.KernelRef n)
    (result : RustM RegistrationBeaconRecordExecutor.Result) (env : EnvState Auxiliary) :
    ((RegistrationNativePlatformPairedBeaconService.after
      (fun query => StateT.lift (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment query)) owner kernel result).run env).IsQueryBoundP StageHash 0 := by
  cases result with
  | fail error | div => trivial
  | ok result => cases result with
    | Err aborted => trivial
    | Ok completed =>
      simpa only [RegistrationNativePlatformPairedBeaconService.after, StateT.run_bind, StateT.run_lift,
        StateT.run_pure, bind_pure_comp, StateT.run_map, Functor.map_map, isQueryBoundP_map_iff] using
        administrative (.inr (.installBeacon owner
          ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ (kernel completed))) (by simp [effectKind])

/-- Every actual owner install, refusal or abort retains its zero public-hash bill and original state effects. -/
theorem installed (owner current : SelectedOwner source)
    (kernel : registration.CompletedBeacon → PqxdhRecordLiftInterface.KernelRef n)
    (result : RustM RegistrationBeaconRecordExecutor.Result) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformBeaconMaterialFrontend.installed
      RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment owner kernel result).run current).run env).IsQueryBoundP StageHash 0 := by
  unfold RegistrationNativePlatformBeaconMaterialFrontend.installed
  simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left]
  apply (isQueryBoundP_bind (install_only owner.worldOwner kernel result env) (m := 0) ?_).mono (by omega)
  intro result _
  exact after owner current result.1 result.2

/-- The complete actual selected opening keeps all native KDF/installation work while adding zero explicit public hashes. -/
theorem selected (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected owner ready reference).run current).run env).IsQueryBoundP StageHash 0 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected
  simp only [StateT.run_bind, StateT.run_lift, RegistrationBeaconMaterialRead.charge, StateT.run_modify, pure_bind]
  split_ifs
  all_goals
    simp only [StateT.run_pure, StateT.run_modify, pure_bind, StateT.run_bind, StateT.run_lift,
      bind_pure_comp, bind_map_left]
    apply (isQueryBoundP_bind
      (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedHash.ctx_program _ 0 (opening _ _ _)) (m := 0) ?_).mono (by omega)
    intro result _
    exact installed owner current _ result _

/-- Every actual material choice fits the original two-hash completion allowance on all native outcomes. -/
theorem branch (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch crypto writer selectedSlot knownKeys owner ready choice).run current).run env).IsQueryBoundP StageHash 2 := by
  cases choice with
  | known output => exact chosen crypto writer owner current ready (.known output) env
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, ite_eq_left same] using
        (selected owner current ready reference env).mono (by decide : 0 ≤ 2)
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, ite_eq_right same,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.other]
      exact chosen crypto writer owner current ready _ env

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash.environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash.environment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash.chosen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash.chosen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash.opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash.opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash.installed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash.installed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash.selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash.branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconHash.branch
