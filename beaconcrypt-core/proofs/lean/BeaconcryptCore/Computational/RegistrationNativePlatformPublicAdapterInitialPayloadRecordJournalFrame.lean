-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationBeaconReferenceNativeRecord
import BeaconcryptCore.Computational.RegistrationStateView
/-! Operational laws for forgetting only the private fine record-request journal. Both poststates are projected; source owners, auxiliary state, agreement requests, receipts, replies and every external effect remain exact. These composition laws will be instantiated by actual frontend callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
open RegistrationWorldAgreementCompiler (EnvState)
variable {Owner Auxiliary A B I : Type} {spec : OracleSpec I}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

abbrev erase := @RegistrationBeaconReferenceNativeRecord.erase
abbrev M (Owner Auxiliary : Type) (m : Type → Type) := StateT Owner (StateT (EnvState Auxiliary) m)

def observe (result : (A × Owner) × EnvState Auxiliary) : (A × Owner) × EnvState Auxiliary :=
  (result.1, erase result.2)

def Frame (work : M Owner Auxiliary m A) : Prop := ∀ owner env,
  observe <$> (work.run owner).run env = observe <$> (work.run owner).run (erase env)

theorem erase_idem (env : EnvState Auxiliary) : erase (erase env) = erase env := rfl

theorem pure_frame (value : A) : Frame (pure value : M Owner Auxiliary m A) := by
  intro owner env
  simp only [StateT.run_pure, map_pure, observe, erase_idem]

theorem bind_frame (work : M Owner Auxiliary m A) (next : A → M Owner Auxiliary m B)
    (first : Frame work) (later : ∀ value, Frame (next value)) : Frame (work >>= next) := by
  intro owner env
  simp only [StateT.run, StateT.monad_bind_def, StateT.bind, map_bind]
  calc
    _ = (observe <$> (work.run owner).run env) >>= fun result =>
        observe <$> ((next result.1.1).run result.1.2).run result.2 := by
      rw [bind_map_left]
      apply bind_congr
      intro result
      exact later result.1.1 result.1.2 result.2
    _ = (observe <$> (work.run owner).run (erase env)) >>= fun result =>
        observe <$> ((next result.1.1).run result.1.2).run result.2 := by rw [first owner env]
    _ = _ := by
      rw [bind_map_left]
      apply bind_congr
      intro result
      exact (later result.1.1 result.1.2 result.2).symm

theorem program_frame (handler : QueryImpl spec (M Owner Auxiliary m))
    (framed : ∀ query, Frame (handler query)) (work : OracleComp spec A) : Frame (simulateQ handler work) := by
  induction work using OracleComp.inductionOn with
  | pure value => simpa only [simulateQ_pure] using pure_frame value
  | query_bind query next ih =>
    simpa only [simulateQ_bind, simulateQ_spec_query] using
      bind_frame (handler query) (fun value => simulateQ handler (next value)) (framed query) ih

theorem external_frame (work : m A) :
    Frame (StateT.lift (StateT.lift work) : M Owner Auxiliary m A) := by
  intro owner env
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, Functor.map_map, observe, erase_idem]

theorem get_frame : Frame (get : M Owner Auxiliary m Owner) := by
  intro owner env
  simp only [StateT.run_get, StateT.run_pure, map_pure, observe, erase_idem]

theorem modify_frame (change : Owner → Owner) : Frame (modify change : M Owner Auxiliary m Unit) := by
  intro owner env
  simp only [StateT.run_modify, StateT.run_pure, map_pure, observe, erase_idem]

theorem environment_frame (change : EnvState Auxiliary → EnvState Auxiliary)
    (commutes : ∀ env, erase (change env) = erase (change (erase env))) :
    Frame (StateT.lift (modify change) : M Owner Auxiliary m Unit) := by
  intro owner env
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_pure, observe]
  rw [commutes env]

theorem env_external_frame (work : m A) :
    RegistrationStateView.Stable (erase (Auxiliary := Auxiliary)) (StateT.lift work) := by
  intro env
  simp only [StateT.run_lift, bind_pure_comp, Functor.map_map, Prod.map, id_eq, erase_idem]

theorem env_modify_frame (change : EnvState Auxiliary → EnvState Auxiliary)
    (commutes : ∀ env, erase (change env) = erase (change (erase env))) :
    RegistrationStateView.Stable erase (modify change : StateT (EnvState Auxiliary) m Unit) := by
  intro env
  simp only [StateT.run_modify, map_pure, Prod.map, id_eq]
  rw [commutes env]

theorem lift_frame (work : StateT (EnvState Auxiliary) m A)
    (framed : RegistrationStateView.Stable erase work) : Frame (StateT.lift work : M Owner Auxiliary m A) := by
  intro owner env
  have same := congrArg (Functor.map (fun result : A × EnvState Auxiliary => ((result.1, owner), result.2))) (framed env)
  simpa only [StateT.run_lift, bind_pure_comp, StateT.run_map, Functor.map_map, Prod.map, id_eq, observe] using same

theorem map_frame (work : M Owner Auxiliary m A) (convert : A → B) (framed : Frame work) : Frame (convert <$> work) := by
  rw [map_eq_bind_pure_comp]
  exact bind_frame _ _ framed (fun value => pure_frame (convert value))

theorem set_frame (value : Owner) : Frame (set value : M Owner Auxiliary m Unit) := by
  intro owner env
  simp only [StateT.run_set, StateT.run_pure, map_pure, observe, erase_idem]

theorem interpret_frame {Index : Type} {queries : OracleSpec Index}
    (implementation : QueryImpl queries m) (work : M Owner Auxiliary (OracleComp queries) A)
    (framed : Frame work) : Frame (fun owner env => simulateQ implementation ((work.run owner).run env)) := by
  intro owner env
  have same := congrArg (simulateQ implementation) (framed owner env)
  simpa only [StateT.run, simulateQ_map] using same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.erase_idem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.erase_idem
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.pure_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.pure_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.bind_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.bind_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.program_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.external_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.external_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.get_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.get_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.modify_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.modify_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.environment_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.environment_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.env_external_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.env_external_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.env_modify_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.env_modify_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.lift_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.lift_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.map_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.map_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.set_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.set_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.interpret_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame.interpret_frame
