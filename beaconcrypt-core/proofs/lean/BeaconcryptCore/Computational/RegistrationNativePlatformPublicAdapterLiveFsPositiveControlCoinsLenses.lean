-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCoinsLeaves
/-! Stronger first-phase query certificates pass through the actual native, observation and frontend state joins. They retain the complete state reached by every body and preserve the original fresh-current commit order. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)

/-- Stateful sequencing certifies each continuation at its actual reached state. -/
theorem state_bind_only {State A B : Type} (first : StateT State (OracleComp CellSpec) A)
    (next : A → StateT State (OracleComp CellSpec) B)
    (head : ∀ state, (first.run state).AllQueriesSatisfy OnlyCoins)
    (tail : ∀ reply state, ((next reply).run state).AllQueriesSatisfy OnlyCoins) (state : State) :
    ((first >>= next).run state).AllQueriesSatisfy OnlyCoins :=
  allQueriesSatisfy_bind (head state) (fun reply => tail reply.1 reply.2)

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

/-- Actual native Get keeps its original mask and remains pure. -/
theorem get_only (state : StateH n source P KemSK) :
    (getNativeH.run state).AllQueriesSatisfy OnlyCoins :=
  native_only _ (fun _ => allQueriesSatisfy_pure _ _) state

/-- Actual native Put keeps the original mask and writes the supplied native fields purely. -/
theorem put_only (native : NativeH n source P) (state : StateH n source P KemSK) :
    ((putNativeH native).run state).AllQueriesSatisfy OnlyCoins :=
  native_only _ (fun _ => allQueriesSatisfy_pure _ _) state

/-- The original native finishing mask adds no query to its complete reached result. -/
theorem finish_native_only (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (safe : ∀ state, (work.run state).AllQueriesSatisfy OnlyCoins) (state : StateH n source P KemSK) :
    ((finishNativeH work).run state).AllQueriesSatisfy OnlyCoins :=
  onlyCoins_map _ _ (safe state)

/-- Observation lifting retains the existing local observations and actual persistent poststate. -/
theorem observed_lift_only (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (safe : ∀ state, (work.run state).AllQueriesSatisfy OnlyCoins)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((liftObservedH work).run state).AllQueriesSatisfy OnlyCoins :=
  onlyCoins_map _ _ (safe state.2)

/-- Returning the actual per-call observations retains the complete low reply and reached state. -/
theorem observed_run_only (work : OM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (safe : ∀ state, (work.run state).AllQueriesSatisfy OnlyCoins) (state : StateH n source P KemSK) :
    ((runObservedH work).run state).AllQueriesSatisfy OnlyCoins :=
  onlyCoins_map _ _ (safe ([], state))

/-- Frontend locals are committed onto the state actually reached by the certified source body. -/
theorem frontend_lens_only
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) A)
    (safe : ∀ frontend state, ((work.run frontend).run state).AllQueriesSatisfy OnlyCoins)
    (state : StateH n source P KemSK) :
    ((frontendWorkH work).run state).AllQueriesSatisfy OnlyCoins := by
  unfold frontendWorkH
  exact state_bind_only _ _ get_only
    (fun before => state_bind_only _ _ (safe _)
      (fun result => state_bind_only _ _ get_only
        (fun current => state_bind_only _ _ (put_only _) (fun _ _ => allQueriesSatisfy_pure _ _)))) state

/-- Beacon owner and environment locals are committed onto the actual reached persistent state. -/
theorem beacon_lens_only
    (work : StateT (RegistrationNativeBeaconFrontend.State source)
      (StateT EnvH (HM (n := n) (source := source) (P := P) (KemSK := KemSK))) A)
    (safe : ∀ owners env state, (((work.run owners).run env).run state).AllQueriesSatisfy OnlyCoins)
    (state : StateH n source P KemSK) :
    ((beaconWorkH work).run state).AllQueriesSatisfy OnlyCoins := by
  unfold beaconWorkH
  exact state_bind_only _ _ get_only
    (fun before => state_bind_only _ _ (safe _ _)
      (fun result => state_bind_only _ _ get_only
        (fun current => state_bind_only _ _ (put_only _) (fun _ _ => allQueriesSatisfy_pure _ _)))) state

/-- Lifting an actual coin-only AST preserves its full value and incoming local state. -/
theorem state_lift_only {State Value : Type} (work : OracleComp CellSpec Value)
    (safe : work.AllQueriesSatisfy OnlyCoins) (state : State) :
    ((StateT.lift work : StateT State (OracleComp CellSpec) Value).run state).AllQueriesSatisfy OnlyCoins :=
  allQueriesSatisfy_bind safe (fun _ => allQueriesSatisfy_pure _ _)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.state_bind_only' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.state_bind_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.get_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.get_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.put_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.put_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_native_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_native_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_lift_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_lift_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_run_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_run_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_lens_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_lens_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_lens_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_lens_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.state_lift_only' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.state_lift_only
