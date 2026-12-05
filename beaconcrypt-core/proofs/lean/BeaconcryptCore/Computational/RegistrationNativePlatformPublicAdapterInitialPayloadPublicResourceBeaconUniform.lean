-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformBeaconMaterialBills
/-! Actual initial Beacon completion retains a conservative128-byte source seed allowance across known, nonselected and selected branches. Selected opening itself adds no public uniform request. Every actual owner installation, abort and native failure remains present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform
open PqxdhRecordLiftInterface (EnvEffects Slot effectKind)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_bind weighted_mono)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform (bill)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform (effectBill)
open AdaptiveCtxDynamicKnownBounds (UniformRoute)
variable {n : Nat} {Auxiliary A : Type} {source : RegistrationNativeMldsa.Source}

/-- The actual Beacon environment forwards source coins and conservative installation costs through the shared Stage ledger. -/
theorem environment (work : OracleComp (EnvEffects n) A) (cap : Nat) (bounded : Weighted effectBill work cap) :
    Weighted bill (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment work) cap := by
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate effectBill bill _ work cap bounded
  intro query
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment,
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.sourceBill,
    RegistrationNativePlatformNativeBuildBills.effectCost, RegistrationNativePlatformPublicExternalBuild.IsExternal,
    ite_false, Nat.add_zero, RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.effect_expansion] using
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.effects (.inl query)

/-- Complete literal known-output opening and owner installation retain both conservative administrative seed charges. -/
theorem chosen (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (choice : RegistrationNativePairedChoice.Choice n) (env : EnvState Auxiliary) :
    Weighted bill
      (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer
        RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment owner ready choice).run current).run env) 128 := by
  apply environment
  simpa [RegistrationNativePlatformBeaconMaterialBills.recordBill, RegistrationNativePublicationCosts.hashCost,
    RegistrationNativeCreateCosts.administrativeCost] using
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBackendUniform.effect_budget _ _ _
      (RegistrationNativePlatformBeaconMaterialBills.program_bound crypto writer owner current ready choice env .coin)
      (RegistrationNativePlatformBeaconMaterialBills.program_bound crypto writer owner current ready choice env .administrative)

/-- The literal selected initial opening adds no public source coin before its actual raw reply. -/
theorem opening (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (nonce : CtxRomAuth.CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed).IsQueryBoundP UniformRoute 0 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client
  split
  · split
    · exact isQueryBoundP_pure _ _ _
    · simp [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.rawCall,
        isQueryBoundP_map_iff, isQueryBoundP_query_iff, UniformRoute, AdaptiveCtxQueryBounds.SourceUniform]
  · exact isQueryBoundP_pure _ _ _

private theorem administrative (query : (EnvEffects n).Domain) (admin : effectKind query = .administrative) :
    Weighted bill (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment query) 64 := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment,
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.sourceBill,
    RegistrationNativePlatformNativeBuildBills.effectCost, RegistrationNativePlatformPublicExternalBuild.IsExternal,
    admin, ite_false, ite_true, Nat.mul_one, Nat.zero_add, Nat.add_zero, reduceCtorEq] using
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.effects (.inl query)

private theorem abort (owner current : SelectedOwner source) (env : EnvState Auxiliary) :
    Weighted (bill (n := n))
      (((RegistrationNativePlatformBeaconMaterialFrontend.abort
        RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment owner).run current).run env) 64 := by
  simpa only [RegistrationNativePlatformBeaconMaterialFrontend.abort, StateT.run_bind, StateT.run_lift,
    StateT.run_pure, bind_pure_comp, StateT.run_map, Functor.map_map, Weighted, isQueryBound_map_iff] using
    administrative (.inr (.advanceOwner owner.worldOwner .aborted)) (by simp [effectKind])

private theorem after (owner current : SelectedOwner source) (result : RustM RegistrationNativePairedBeaconService.Result) (env : EnvState Auxiliary) :
    Weighted (bill (n := n))
      (((RegistrationNativePlatformBeaconMaterialFrontend.after
        RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment owner result).run current).run env) 64 := by
  cases result with
  | fail error | div =>
    simpa only [RegistrationNativePlatformBeaconMaterialFrontend.after, seqRight_eq_bind, StateT.run_bind,
      StateT.run_pure, bind_pure_comp, StateT.run_map, Functor.map_map, Weighted, isQueryBound_map_iff] using abort owner current env
  | ok result => cases result with
    | Err aborted =>
      simpa only [RegistrationNativePlatformBeaconMaterialFrontend.after, seqRight_eq_bind, StateT.run_bind,
        StateT.run_pure, bind_pure_comp, StateT.run_map, Functor.map_map, Weighted, isQueryBound_map_iff] using abort owner current env
    | Ok completed => trivial

private theorem install_only (owner : Nat) (kernel : registration.CompletedBeacon → PqxdhRecordLiftInterface.KernelRef n)
    (result : RustM RegistrationBeaconRecordExecutor.Result) (env : EnvState Auxiliary) :
    Weighted bill
      ((RegistrationNativePlatformPairedBeaconService.after
        (fun query => StateT.lift (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment query)) owner kernel result).run env) 64 := by
  cases result with
  | fail error | div => trivial
  | ok result => cases result with
    | Err aborted => trivial
    | Ok completed =>
      simpa only [RegistrationNativePlatformPairedBeaconService.after, StateT.run_bind, StateT.run_lift,
        StateT.run_pure, bind_pure_comp, StateT.run_map, Functor.map_map, Weighted, isQueryBound_map_iff] using
        administrative (.inr (.installBeacon owner
          ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩ (kernel completed))) (by simp [effectKind])

/-- Actual owner installation and following abort-or-success work retain their two conservative administrative source charges. -/
theorem installed (owner current : SelectedOwner source)
    (kernel : registration.CompletedBeacon → PqxdhRecordLiftInterface.KernelRef n)
    (result : RustM RegistrationBeaconRecordExecutor.Result) (env : EnvState Auxiliary) :
    Weighted bill
      (((RegistrationNativePlatformBeaconMaterialFrontend.installed
        RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment owner kernel result).run current).run env) 128 := by
  unfold RegistrationNativePlatformBeaconMaterialFrontend.installed
  simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left]
  apply weighted_bind _ _ _ 64 64 (install_only owner.worldOwner kernel result env)
  intro result
  exact after owner current result.1 result.2

/-- The complete actual selected opening keeps its native KDF and installer histories with no additional public coins beyond the administrative envelope. -/
theorem selected (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n) (env : EnvState Auxiliary) :
    Weighted bill
      (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected owner ready reference).run current).run env) 128 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected
  simp only [StateT.run_bind, StateT.run_lift, RegistrationBeaconMaterialRead.charge, StateT.run_modify, pure_bind]
  split_ifs
  all_goals
    simp only [StateT.run_pure, StateT.run_modify, pure_bind, StateT.run_bind, StateT.run_lift,
      bind_pure_comp, bind_map_left]
    apply weighted_mono _ _ (0 + 128) _ ?_ (by omega)
    apply weighted_bind _ _ _ 0 128
      (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniform.ctx_program _ 0 (opening _ _ _))
    intro result
    exact installed owner current _ result _

/-- Every literal known, nonselected or selected completion fits the same source uniform envelope on all native outcomes. -/
theorem branch (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) (env : EnvState Auxiliary) :
    Weighted bill
      (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch crypto writer selectedSlot knownKeys owner ready choice).run current).run env) 128 := by
  cases choice with
  | known output => exact chosen crypto writer owner current ready (.known output) env
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, ite_eq_left same] using
        selected owner current ready reference env
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, ite_eq_right same,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.other]
      exact chosen crypto writer owner current ready _ env

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform.environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform.environment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform.chosen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform.chosen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform.opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform.opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform.installed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform.installed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform.selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform.branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceBeaconUniform.branch
