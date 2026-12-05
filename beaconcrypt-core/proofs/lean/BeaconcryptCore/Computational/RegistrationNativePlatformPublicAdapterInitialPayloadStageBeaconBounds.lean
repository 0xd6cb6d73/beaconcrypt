-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon
/-! The literal initial Beacon record has one possible selected opening. Its KDF accounting and every owner abort/install transition are retained and add no private initial-key calls. Known material executes its original local source without a private component call. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds
open BeaconcryptCore.Refinement
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds (StagePrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
variable {n : Nat} {Auxiliary A : Type} {source : RegistrationNativeMldsa.Source}

/-- Every parsed initial opening, malformed response and frame rejection is charged by its actual one-call source tree. -/
theorem opening (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (nonce : CtxRomAuth.CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed).IsQueryBoundP IsPrivate 1 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client
  split
  · split
    · exact isQueryBoundP_pure _ _ _
    · simp only [isQueryBoundP_map_iff, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.rawCall]
      rw [isQueryBoundP_query_iff]
      intro _
      decide
  · exact isQueryBoundP_pure _ _ _

/-- Original Beacon environment work forwards only shared effects, including all abort and installer branches. -/
theorem environment (work : OracleComp (EnvEffects n) A) :
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment work).IsQueryBoundP StagePrivate 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ _ 0 (isQueryBoundP_false _ 0)
  intro query
  exact RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.effects (.inl query)

/-- The literal known-key completion keeps its complete native controller and has no selected-private query. -/
theorem chosen (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (choice : RegistrationNativePairedChoice.Choice n) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer
      RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment owner ready choice).run current).run env).IsQueryBoundP StagePrivate 0 :=
  environment _

/-- Every actual installation outcome, including refusal, failure and abort, adds no selected-private call. -/
theorem installed (owner current : SelectedOwner source)
    (kernel : registration.CompletedBeacon → PqxdhRecordLiftInterface.KernelRef n)
    (result : RustM RegistrationBeaconRecordExecutor.Result) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformBeaconMaterialFrontend.installed
      RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment owner kernel result).run current).run env).IsQueryBoundP StagePrivate 0 := by
  rw [← RegistrationNativePlatformBeaconMaterialFrontend.installed_run]
  exact environment _

/-- The complete selected initial Beacon continuation has at most one private call, with all KDF charges and owner transitions retained. -/
theorem selected (owner current : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected owner ready reference).run current).run env).IsQueryBoundP StagePrivate 1 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected
  simp only [StateT.run_bind, StateT.run_lift, RegistrationBeaconMaterialRead.charge,
    StateT.run_modify, pure_bind]
  split_ifs
  all_goals
    simp only [StateT.run_pure, StateT.run_modify, pure_bind, StateT.run_bind, StateT.run_lift,
      bind_pure_comp, bind_map_left]
    apply (isQueryBoundP_bind
      (RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.ctx_program _ 1 (opening _ _ _)) (m := 0) ?_).mono (by omega)
    intro result _
    exact installed owner current _ result _

/-- The complete material choice preserves the one-opening allowance; actual known and nonselected branches use their original source bodies. -/
theorem branch (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) (env : EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch crypto writer selectedSlot knownKeys owner ready choice).run current).run env).IsQueryBoundP StagePrivate 1 := by
  cases choice with
  | known output => exact (chosen crypto writer owner current ready (.known output) env).mono (by omega)
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, ite_eq_left same] using
        selected owner current ready reference env
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch, ite_eq_right same,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.other]
      exact (chosen crypto writer owner current ready _ env).mono (by omega)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.environment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.chosen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.chosen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.installed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.installed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeaconBounds.branch
