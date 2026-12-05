-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector
/-! Actual corrected Finish keeps an additional private first-record Stage tape. Every other typed callback and every native root receipt keeps its original complete state. Removing only this tape gives the identical prior root collector, including its callback clock and opening snapshot. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated
open PqxdhServerAuthExperiment (Setup Checks)
variable {n : Nat} {I KemSK E S A B : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Tape := List RegistrationNativePlatformPublicAdapterSourceTrace.Stage
abbrev Low := RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "BeaconM" => RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State)

/-- Owner/environment packing commutes with the returned value map while retaining both complete updated states. -/
theorem beacon_map (f : A → B) (work : BeaconM A) :
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon (f <$> work) =
      f <$> RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon work := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon, StateT.run_map,
    map_bind, bind_map_left, map_pure]

noncomputable def typed (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) :
    QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT Tape (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))))
  | .inr (.finish index packet) => fun past => RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish (n := n) (E := E) setup
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) id index packet).run past)
  | query => StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire query)

/-- The actual observed typed callback erases to the complete prior typed source tree for every reply and failure. -/
theorem typed_erase (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (past : Tape) :
    Prod.fst <$> (typed (n := n) (source := source) (E := E) setup checks wire query).run past =
      RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire query := by
  cases query with
  | inl query => simp only [typed, StateT.run_lift, bind_pure_comp, Functor.map_map]; exact id_map _
  | inr query =>
    cases query <;> first
      | exact (beacon_map Prod.fst _).symm.trans (congrArg RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish_erase setup _ id _ _ past))
      | (simp only [typed, StateT.run_lift, bind_pure_comp, Functor.map_map]; exact id_map _)

/-- Whole adaptive typed source execution retains every original oracle choice after private first-record observation erasure. -/
theorem typed_program_erase (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (past : Tape) :
    Prod.fst <$> (simulateQ (typed (n := n) (source := source) (E := E) setup checks wire) work).run past =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire) work := by
  induction work using OracleComp.inductionOn generalizing past with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, ih]
    have law := congrArg (fun operation => operation >>= fun reply =>
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire) (next reply))
        (typed_erase (n := n) (source := source) (E := E) setup checks wire query past)
    simpa only [bind_map_left] using law

noncomputable def free (setup : Setup base KemSK) (checks : Checks) :
    QueryImpl Low (StateT Tape (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))) := fun query =>
  simulateQ (typed setup checks RegistrationNativeConcreteCodec.wire)
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query))

/-- Parsing and all original low refusals are unchanged by the private Finish tape. -/
theorem free_erase (setup : Setup base KemSK) (checks : Checks) (query : Low.Domain) (past : Tape) :
    Prod.fst <$> (free (n := n) (source := source) (E := E) setup checks query).run past =
      RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query :=
  typed_program_erase setup checks RegistrationNativeConcreteCodec.wire _ past

abbrev State (S : Type) := (S × RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace S) × Tape

noncomputable def low (setup : Setup base KemSK) (checks : Checks)
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl Low (StateT (State S) ProbComp) := fun query before =>
  (fun result => (result.1.1, result.2, result.1.2)) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation)
      ((free setup checks query).run before.2)).run
        (before.1.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.enter query before.1.1 before.1.2)

/-- Erasing only the extra Finish tape returns the identical original collector including its full root history and callback opening state. -/
theorem low_erase (setup : Setup base KemSK) (checks : Checks)
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : Low.Domain) (before : State S) :
    Prod.map id Prod.fst <$> (low setup checks implementation query).run before =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks implementation query).run before.1 := by
  have law := congrArg (fun operation =>
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation) operation).run
      (before.1.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.enter query before.1.1 before.1.2))
    (free_erase (n := n) (source := source) (E := E) setup checks query before.2)
  simp only [simulateQ_map, StateT.run_map] at law
  simpa only [low, RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low,
    StateT.run, Functor.map_map, Prod.map_def, id_eq] using law

/-- All adaptive low continuations erase to the exact earlier root collector, preserving the complete original source sampler. -/
theorem low_program_erase (setup : Setup base KemSK) (checks : Checks)
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp Low A) (before : State S) :
    Prod.map id Prod.fst <$> (simulateQ (low setup checks implementation) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks implementation) work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (low_erase setup checks implementation) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.beacon_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.beacon_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed_program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.typed_program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low_program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low_program_erase
