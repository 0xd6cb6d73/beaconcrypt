-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietLayers
/-! Nested output maps and the original Beacon opening continuations add no disclosure effect. Full owner/environment/observation state associations and every Rust refusal branch remain explicit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)

/-- Mapping a two-layer result retains both reached states. -/
theorem state_map_quiet2 {Outer Inner A B : Type} (f : A → B)
    (work : StateT Outer (StateT Inner (OracleComp CellSpec)) A)
    (quiet : ∀ outer inner, ((work.run outer).run inner).AllQueriesSatisfy NonReveal)
    (outer : Outer) (inner : Inner) :
    (((f <$> work).run outer).run inner).AllQueriesSatisfy NonReveal := by
  simp only [StateT.run_map]
  exact quiet_map _ _ (quiet outer inner)

/-- Mapping a three-layer result retains all reached local and persistent states. -/
theorem state_map_quiet3 {Outer Middle Inner A B : Type} (f : A → B)
    (work : StateT Outer (StateT Middle (StateT Inner (OracleComp CellSpec))) A)
    (quiet : ∀ outer middle inner, (((work.run outer).run middle).run inner).AllQueriesSatisfy NonReveal)
    (outer : Outer) (middle : Middle) (inner : Inner) :
    ((((f <$> work).run outer).run middle).run inner).AllQueriesSatisfy NonReveal := by
  simp only [StateT.run_map]
  exact quiet_map _ _ (quiet outer middle inner)

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

/-- The original opening continuation returns failure/divergence without invoking a later callback. -/
theorem continue_open_quiet (action : RustM A)
    (next : A → BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH)
    (quiet : ∀ value owners env state, ((((next value).run owners).run env).run state).AllQueriesSatisfy NonReveal)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((continueOpenH action next).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  cases action with
  | fail error => exact allQueriesSatisfy_pure _ _
  | div => exact allQueriesSatisfy_pure _ _
  | ok value => exact quiet value owners env state

/-- The original opening Result continuation retains its exact negative Beacon state. -/
theorem continue_open_result_quiet (action : RustM (core.result.Result A pqxdh.BeaconAborted))
    (next : A → BM (n := n) (source := source) (P := P) (KemSK := KemSK) OpenResultH)
    (quiet : ∀ value owners env state, ((((next value).run owners).run env).run state).AllQueriesSatisfy NonReveal)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((continueOpenResultH action next).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  cases action with
  | fail error => exact allQueriesSatisfy_pure _ _
  | div => exact allQueriesSatisfy_pure _ _
  | ok outcome => cases outcome with
    | Err aborted => exact allQueriesSatisfy_pure _ _
    | Ok value => exact quiet value owners env state

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_map_quiet2' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_map_quiet2

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_map_quiet3' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_map_quiet3

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.continue_open_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.continue_open_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.continue_open_result_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.continue_open_result_quiet
