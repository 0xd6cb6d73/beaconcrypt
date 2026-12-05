-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformGenericBundle
/-! The actual dynamic Bundle writer does not add hidden seed installation. Its source program retains arbitrary writer allocation/error replies and all native/owner/environment state. This extends the literal Beacon callback audit across the effectful serializer, without replacing it by a successful pure writer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet
open BeaconcryptCore.Refinement
variable {n : Nat} {E KemSK Auxiliary Value Output : Type} {source : RegistrationNativeMldsa.Source}
local notation "Spec" => RegistrationNativePlatformGenericBundle.Spec E n KemSK
local notation "M" => RegistrationNativePlatformGenericBundle.M source Auxiliary (OracleComp Spec)

def Bad : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain → Prop
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.Hidden (KemSK := KemSK) query
  | .inr _ => False

instance : DecidablePred (Bad (n := n) (E := E) (KemSK := KemSK)) := fun query => by
  cases query with
  | inl query => change Decidable (RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.Hidden (KemSK := KemSK) query); infer_instance
  | inr query => exact isFalse (fun impossible => impossible)

def Quiet (work : M Value) : Prop := ∀ owners environment,
  ((work.run owners).run environment).IsQueryBoundP (Bad (E := E) (KemSK := KemSK)) 0

theorem pure_quiet (value : Value) : Quiet (n := n) (E := E) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) (pure value) := by
  intro owners environment
  simp only [StateT.run_pure, isQueryBoundP_pure]

theorem bind_quiet (first : M Value) (next : Value → M Output)
    (initial : Quiet first) (later : ∀ value, Quiet (next value)) : Quiet (first >>= next) := by
  intro owners environment
  change (((first.run owners).run environment) >>= fun outcome =>
    ((next outcome.1.1).run outcome.1.2).run outcome.2).IsQueryBoundP Bad (0 + 0)
  exact isQueryBoundP_bind (initial owners environment) (fun outcome _ => later outcome.1.1 outcome.1.2 outcome.2)

theorem legacy_quiet (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconQuiet.Quiet work) :
    Quiet (E := E) (RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift work) := by
  intro owners environment
  apply (quiet owners environment).simulateQ_of_step
  · intro query counted
    simp [RegistrationNativePlatformGenericBundle.trustedLift, isQueryBoundP_query_iff]
  · intro query uncounted
    simp [RegistrationNativePlatformGenericBundle.trustedLift, isQueryBoundP_query_iff, Bad, uncounted]

theorem writer_quiet (work : OracleComp (AdapterRegistrationWriterRequestMonad.Spec E) Value) :
    (simulateQ (RegistrationNativePlatformGenericBundle.writerLift (n := n) (KemSK := KemSK)) work).IsQueryBoundP (Bad (E := E) (KemSK := KemSK)) 0 := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact isQueryBoundP_bind (by simp [RegistrationNativePlatformGenericBundle.writerLift, isQueryBoundP_query_iff, Bad])
      (fun reply _ => ih reply)

theorem encoder_quiet (view : registration.InitView) :
    Quiet (source := source) (Auxiliary := Auxiliary) (RegistrationNativePlatformGenericBundle.encoder E (n := n) (KemSK := KemSK) view) := by
  intro owners environment
  simp only [RegistrationNativePlatformGenericBundle.encoder, RegistrationNativePlatformGenericBundle.encoderWith,
    StateT.run_lift, StateT.run_map, bind_pure_comp, isQueryBoundP_map_iff]
  exact writer_quiet _

theorem get_quiet : Quiet (n := n) (E := E) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) get := by
  intro owners environment
  simp [StateT.run_get, StateT.run_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet.pure_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet.pure_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet.bind_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet.bind_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet.legacy_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet.legacy_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet.writer_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet.writer_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet.encoder_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet.encoder_quiet
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet.get_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconBundleQuiet.get_quiet
