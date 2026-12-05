-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCoinsCreateBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCoinsAccept
/-! The original typed and raw Create, Bundle and Accept boundaries inherit their actual coin-only callbacks. All original pin and packet parsing, Rust result projection, observations and reached states remain explicit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
attribute [local irreducible] RegistrationNativeBeaconFrontend.create RegistrationNativePlatformGenericBundle.program
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

private theorem state_map_only {State A B : Type} (f : A → B) (work : StateT State (OracleComp CellSpec) A)
    (safe : ∀ state, (work.run state).AllQueriesSatisfy OnlyCoins) (state : State) :
    ((f <$> work).run state).AllQueriesSatisfy OnlyCoins := by
  simpa only [StateT.run_map] using onlyCoins_map (fun result => (f result.1, result.2)) (work.run state) (safe state)

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)

/-- The original typed Create dispatch retains its complete actual callback and observation state. -/
theorem typed_create_only (exposed : Bool) (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((typedH cfg index exposed (.inr (.create edPin mlPin keyId))).run state).AllQueriesSatisfy OnlyCoins :=
  observed_lift_only _
    (create_only cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge edPin mlPin keyId) state

/-- Typed Bundle maps only the actual Rust reply and preserves its complete reached state. -/
theorem typed_bundle_only (exposed : Bool) (owner : Nat)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((typedH cfg index exposed (.inr (.bundle owner))).run state).AllQueriesSatisfy OnlyCoins :=
  observed_lift_only _ (state_map_only _ _
    (bundle_only cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer owner)) state

/-- Typed Accept keeps the original pre-tick exposure choice and complete observations. -/
theorem typed_accept_only (exposed : Bool) (packet : registration.InitPacket)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((typedH cfg index exposed (.inr (.accept packet))).run state).AllQueriesSatisfy OnlyCoins :=
  accept_observed_only cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index packet state

set_option backward.isDefEq.respectTransparency false in
/-- Raw Create keeps both original pin parsers and every early refusal before the actual typed callback. -/
theorem low_create_only (parsed : Nat) (edPin mlPin : Slice U8) (keyId : U64) (state : StateH n source P KemSK) :
    ((lowH cfg index parsed (.inl (.inr (.create edPin mlPin keyId)))).run state).AllQueriesSatisfy OnlyCoins := by
  refine observed_run_only _ (fun observed => ?_) state
  simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, simulateQ_spec_query,
    RegistrationNativeRawAdapter.adapter]
  split
  all_goals simp only [simulateQ_map, simulateQ_spec_query, simulateQ_pure,
    StateT.run_map, StateT.run_pure, allQueriesSatisfy_pure]
  exact onlyCoins_map _ _ (typed_create_only cfg index _ _ _ _ observed)

set_option backward.isDefEq.respectTransparency false in
/-- Raw Bundle projects only the original Rust reply and retains the callback's reached state. -/
theorem low_bundle_only (parsed owner : Nat) (state : StateH n source P KemSK) :
    ((lowH cfg index parsed (.inl (.inr (.bundle owner)))).run state).AllQueriesSatisfy OnlyCoins := by
  refine observed_run_only _ (fun observed => ?_) state
  simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, simulateQ_spec_query,
    RegistrationNativeRawAdapter.adapter, simulateQ_map, StateT.run_map]
  exact onlyCoins_map _ _ (typed_bundle_only cfg index _ owner observed)

set_option backward.isDefEq.respectTransparency false in
/-- Raw Accept preserves packet-parse refusal and the actual pre-tick typed call with its complete poststate. -/
theorem low_accept_only (parsed : Nat) (raw : Slice U8) (state : StateH n source P KemSK) :
    ((lowH cfg index parsed (.inl (.inr (.accept raw)))).run state).AllQueriesSatisfy OnlyCoins := by
  refine observed_run_only _ (fun observed => ?_) state
  simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, simulateQ_spec_query,
    RegistrationNativeRawAdapter.adapter]
  split <;> simp only [simulateQ_map, simulateQ_spec_query, simulateQ_pure,
    StateT.run_map, StateT.run_pure, allQueriesSatisfy_pure]
  exact onlyCoins_map _ _ (typed_accept_only cfg index _ _ observed)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.typed_create_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.typed_create_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.typed_bundle_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.typed_bundle_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.typed_accept_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.typed_accept_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.low_create_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.low_create_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.low_bundle_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.low_bundle_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.low_accept_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.low_accept_only
