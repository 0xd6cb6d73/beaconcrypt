-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietLeaves
/-! These structural certificates retain the actual reached persistent and local state through the original native, frontend, Beacon and observation lenses. They constrain only disclosure effects, not native state changes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)

/-- Sequencing actual StateT work preserves the structural certificate at every reached state. -/
theorem state_bind_quiet {State A B : Type} (first : StateT State (OracleComp CellSpec) A)
    (next : A → StateT State (OracleComp CellSpec) B)
    (head : ∀ state, (first.run state).AllQueriesSatisfy NonReveal)
    (tail : ∀ reply state, ((next reply).run state).AllQueriesSatisfy NonReveal) (state : State) :
    ((first >>= next).run state).AllQueriesSatisfy NonReveal :=
  allQueriesSatisfy_bind (head state) (fun reply => tail reply.1 reply.2)

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

/-- Get applies its original mask and remains a pure source state update. -/
theorem get_quiet (state : StateH n source P KemSK) :
    (getNativeH.run state).AllQueriesSatisfy NonReveal := by
  apply native_quiet
  intro native
  exact allQueriesSatisfy_pure _ _

/-- Put applies its original mask and remains a pure source state update. -/
theorem put_quiet (native : NativeH n source P) (state : StateH n source P KemSK) :
    ((putNativeH native).run state).AllQueriesSatisfy NonReveal := by
  apply native_quiet
  intro _
  exact allQueriesSatisfy_pure _ _

/-- Native masking preserves an already derived certificate for the full result. -/
theorem finish_native_quiet (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (quiet : ∀ state, (work.run state).AllQueriesSatisfy NonReveal) (state : StateH n source P KemSK) :
    ((finishNativeH work).run state).AllQueriesSatisfy NonReveal := quiet_map _ _ (quiet state)

/-- Lifting ordinary work retains its exact reached persistent state and current observations. -/
theorem observed_lift_quiet (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (quiet : ∀ state, (work.run state).AllQueriesSatisfy NonReveal)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((liftObservedH work).run state).AllQueriesSatisfy NonReveal := quiet_map _ _ (quiet state.2)

/-- Returning the per-call observations retains every query of the actual body. -/
theorem observed_run_quiet (work : OM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (quiet : ∀ state, (work.run state).AllQueriesSatisfy NonReveal) (state : StateH n source P KemSK) :
    ((runObservedH work).run state).AllQueriesSatisfy NonReveal := quiet_map _ _ (quiet ([], state))

/-- The frontend commits onto the persistent state actually reached by the certified body. -/
theorem frontend_lens_quiet
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) A)
    (quiet : ∀ frontend state, ((work.run frontend).run state).AllQueriesSatisfy NonReveal)
    (state : StateH n source P KemSK) :
    ((frontendWorkH work).run state).AllQueriesSatisfy NonReveal := by
  unfold frontendWorkH
  apply state_bind_quiet
  · exact get_quiet
  · intro before
    apply state_bind_quiet
    · exact quiet _
    · intro result
      apply state_bind_quiet
      · exact get_quiet
      · intro current
        apply state_bind_quiet
        · exact put_quiet _
        · intro _ _
          exact allQueriesSatisfy_pure _ _

/-- The Beacon lens retains separate owners, environment and reached persistent state. -/
theorem beacon_lens_quiet
    (work : StateT (RegistrationNativeBeaconFrontend.State source)
      (StateT EnvH (HM (n := n) (source := source) (P := P) (KemSK := KemSK))) A)
    (quiet : ∀ owners env state, (((work.run owners).run env).run state).AllQueriesSatisfy NonReveal)
    (state : StateH n source P KemSK) :
    ((beaconWorkH work).run state).AllQueriesSatisfy NonReveal := by
  unfold beaconWorkH
  apply state_bind_quiet
  · exact get_quiet
  · intro before
    apply state_bind_quiet
    · exact quiet _ _
    · intro result
      apply state_bind_quiet
      · exact get_quiet
      · intro current
        apply state_bind_quiet
        · exact put_quiet _
        · intro _ _
          exact allQueriesSatisfy_pure _ _

/-- The observed Beacon lens commits local fields onto the actual reached World/provider state. -/
theorem beacon_observed_quiet
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (quiet : ∀ owners env state, (((work.run owners).run env).run state).AllQueriesSatisfy NonReveal)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((beaconObservedWorkH work).run state).AllQueriesSatisfy NonReveal := by
  unfold beaconObservedWorkH
  apply state_bind_quiet
  · exact observed_lift_quiet _ get_quiet
  · intro before
    apply state_bind_quiet
    · exact quiet _ _
    · intro result
      apply state_bind_quiet
      · exact observed_lift_quiet _ get_quiet
      · intro current
        apply state_bind_quiet
        · exact observed_lift_quiet _ (put_quiet _)
        · intro _ _
          exact allQueriesSatisfy_pure _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_bind_quiet' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_bind_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.get_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.get_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.put_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.put_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.finish_native_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.finish_native_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.observed_lift_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.observed_lift_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.observed_run_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.observed_run_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.frontend_lens_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.frontend_lens_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_lens_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_lens_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_observed_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_observed_quiet
