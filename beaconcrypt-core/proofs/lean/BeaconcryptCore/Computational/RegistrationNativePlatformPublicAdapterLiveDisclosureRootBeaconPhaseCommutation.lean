-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon
import BeaconcryptCore.Computational.RegistrationNativeBeaconPhaseCommutation
/-! The literal root-aware Beacon agreement, authentication and first-record computations lift from the environment layer. The original early-Aborted owner write therefore commutes through their complete adaptive continuations, with the original root collector left below the unchanged source oracle tree. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationWorldAgreementCompiler (EnvState)
variable {n : Nat} {I KemSK E Auxiliary A B : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Lower := StateT (EnvState Auxiliary) (OracleComp
  (RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))
local notation "L" => Lower (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)
local notation "M" => RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)
local notation "old" => RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (E := E)
local notation "OldLower" => RegistrationNativeBeaconPhaseCommutation.Lower n KemSK Auxiliary

def lift (work : L A) : M A := StateT.lift work

theorem lift_run (work : L A) (owners : List (Owner source)) (env : EnvState Auxiliary) :
    (((lift work : M A).run owners).run env) =
      (fun result => ((result.1, owners), result.2)) <$> work.run env := by
  simp only [lift, StateT.run_lift, bind_pure_comp, StateT.run_map]

theorem lift_pure (value : A) : lift (pure value : L A) = (pure value : M A) := by
  funext owners env
  change (((lift (pure value) : M A).run owners).run env) = (((pure value : M A).run owners).run env)
  simp only [lift_run, StateT.run_pure, map_pure]

theorem lift_bind (work : L A) (next : A → L B) :
    lift (work >>= next) = (lift work >>= fun value => lift (next value) : M B) := by
  funext owners env
  change (((lift (work >>= next) : M B).run owners).run env) = (((lift work >>= fun value => lift (next value) : M B).run owners).run env)
  simp only [lift_run, StateT.run_bind, bind_map_left, map_bind]

theorem simulate_lift {J : Type} {queries : OracleSpec J}
    (handler : QueryImpl queries (L)) (work : OracleComp queries A) :
    simulateQ (fun query => lift (source := source) (handler query)) work = lift (simulateQ handler work) := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, lift_pure]
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, ih, lift_bind]

noncomputable def oldLower (work : OldLower A) : L A := fun environment =>
  simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
      (simulateQ RegistrationNativeKemBeaconCompiler.trusted (work.run environment)))

/-- The original lifted source operation keeps its full mutable environment under the exact root-aware old-interface embedding. -/
theorem old_lift (work : OldLower A) :
    old (RegistrationNativeBeaconPhaseCommutation.lift (source := source) work) = lift (oldLower (E := E) work) := by
  funext owners environment
  change simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (simulateQ RegistrationNativeKemBeaconCompiler.trusted
          (((RegistrationNativeBeaconPhaseCommutation.lift work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary A).run owners).run environment))) =
    (((lift (oldLower work) : M A).run owners).run environment)
  rw [RegistrationNativeBeaconPhaseCommutation.lift_run, lift_run]
  simp only [oldLower, StateT.run, simulateQ_map]


private theorem old_owner_modify (change : List (Owner source) → List (Owner source)) :
    old (modify change : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Unit) = (modify change : M Unit) := by
  rfl


theorem phase_commutes (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) (work : L A) :
    (old (RegistrationNativeBeaconFrontend.updatePhase index phase) *> lift work : M A) = (do
      let result ← lift work
      old (RegistrationNativeBeaconFrontend.updatePhase index phase)
      pure result) := by
  funext owners env
  change (((old (RegistrationNativeBeaconFrontend.updatePhase index phase) *> lift work : M A).run owners).run env) = (((do
    let result ← lift work
    old (RegistrationNativeBeaconFrontend.updatePhase index phase)
    pure result : M A).run owners).run env)
  simp only [seqRight_eq_bind, RegistrationNativeBeaconFrontend.updatePhase, old_owner_modify, StateT.run_bind, StateT.run_modify,
    StateT.run_map, lift_run, pure_bind, map_pure, bind_pure_comp, Functor.map_map]

/-- The literal old-interface embedding preserves source-pure replies and both nested state layers. -/
theorem old_pure (value : A) : old (pure value : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary A) = (pure value : M A) := rfl

/-- The literal old-interface embedding preserves complete source sequencing, including all mutable environment journals. -/
theorem old_bind (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary A)
    (next : A → RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary B) :
    old (work >>= next) = (old work >>= fun value => old (next value) : M B) := by
  funext owners environment
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld,
    StateT.run, StateT.monad_bind_def, StateT.bind, simulateQ_bind]

/-- The whole original adaptive source program retains all leaves and state under its exact old-interface embedding. -/
theorem old_program {J : Type} {queries : OracleSpec J}
    (handler : QueryImpl queries (RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary))
    (work : OracleComp queries A) :
    old (simulateQ handler work) = (simulateQ (fun query => old (handler query)) work : M A) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact old_pure value
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, old_bind, ih]

noncomputable def core (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) : QueryImpl RegistrationAgreementExecutor.Spec L
  | .root request => StateT.lift
      ((RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl request)))
  | query => oldLower (StateT.lift (RegistrationNativeAgreementJournal.core setup owner oneTime query))

/-- Every actual root-aware primitive, including the original new root query, is independent of the outer owner list. -/
theorem core_lift (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationAgreementExecutor.Request) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime query =
      lift (core setup owner oneTime query) := by
  cases query with
  | root request => rfl
  | _ =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore,
      RegistrationNativeAgreementJournal.core_lift, core]
    exact old_lift _

noncomputable def agreement (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) : QueryImpl RegistrationAgreementExecutor.Spec L := fun query => do
  modify fun environment => { environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query }
  core setup owner oneTime query

/-- The exact root-aware agreement retains the full mutable environment journal while lifting every owner-independent continuation. -/
theorem agreement_lift (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationAgreementExecutor.Request) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime query =
      lift (agreement setup owner oneTime query) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement agreement
  rw [lift_bind, core_lift]
  congr 1

noncomputable def authentication (setup : PqxdhServerAuthExperiment.Setup base KemSK) :
    QueryImpl RegistrationAuthenticationExecutor.Spec L := fun query =>
  oldLower (RegistrationNativeBeaconPhaseCommutation.authentication (source := source) setup query)

/-- Every actual lifted authentication callback retains its exact primitive and environment effects below the owner layer. -/
theorem authentication_lift (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationAuthenticationExecutor.Request) :
    old (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := Auxiliary) setup source query) =
      lift (authentication (source := source) setup query) := by
  rw [RegistrationNativeBeaconPhaseCommutation.authentication_lift]
  exact old_lift _

noncomputable def record (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire) :
    QueryImpl RegistrationRecordPrimitives.Spec L := fun query =>
  oldLower (RegistrationNativeBeaconPhaseCommutation.record setup wire query)

/-- Every actual lifted first-record callback retains its exact primitive and mutable environment effects below the owner layer. -/
theorem record_lift (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRecordPrimitives.Request) :
    old (RegistrationNativeBeaconFrontend.record (n := n) (mldsaSource := source) (Auxiliary := Auxiliary) setup wire query) =
      lift (record (source := source) setup wire query) := by
  rw [RegistrationNativeBeaconPhaseCommutation.record_lift]
  exact old_lift _
/-- The actual early owner write commutes through the complete lifted native authentication execution. -/
theorem authentication_phase (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A) :
    (old (RegistrationNativeBeaconFrontend.updatePhase index phase) *>
      old (simulateQ (RegistrationNativeBeaconFrontend.authentication setup source) work) : M A) = (do
      let result ← old (simulateQ (RegistrationNativeBeaconFrontend.authentication setup source) work)
      old (RegistrationNativeBeaconFrontend.updatePhase index phase)
      pure result) := by
  rw [old_program]
  have handlers := funext (authentication_lift (n := n) (E := E) (Auxiliary := Auxiliary) (source := source) setup)
  rw [handlers, simulate_lift]
  exact phase_commutes index phase _

/-- The actual early owner write commutes through the complete root-aware agreement execution. -/
theorem agreement_phase (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (work : OracleComp RegistrationAgreementExecutor.Spec A) :
    (old (RegistrationNativeBeaconFrontend.updatePhase index phase) *>
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement setup owner oneTime) work : M A) = (do
      let result ← simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement setup owner oneTime) work
      old (RegistrationNativeBeaconFrontend.updatePhase index phase)
      pure result) := by
  have handlers := funext (agreement_lift (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime)
  rw [handlers, simulate_lift]
  exact phase_commutes index phase _

/-- The actual early owner write commutes through the complete lifted native first-record execution. -/
theorem record_phase (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (work : OracleComp RegistrationRecordPrimitives.Spec A) :
    (old (RegistrationNativeBeaconFrontend.updatePhase index phase) *>
      old (simulateQ (RegistrationNativeBeaconFrontend.record setup wire) work) : M A) = (do
      let result ← old (simulateQ (RegistrationNativeBeaconFrontend.record setup wire) work)
      old (RegistrationNativeBeaconFrontend.updatePhase index phase)
      pure result) := by
  rw [old_program]
  have handlers := funext (record_lift (n := n) (E := E) (Auxiliary := Auxiliary) (source := source) setup wire)
  rw [handlers, simulate_lift]
  exact phase_commutes index phase _


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.lift_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.lift_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.lift_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.lift_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.lift_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.lift_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.simulate_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.simulate_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.phase_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.phase_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.old_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.core_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.core_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.authentication_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.authentication_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.record_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.record_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.authentication_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.authentication_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.agreement_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.record_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPhaseCommutation.record_phase
