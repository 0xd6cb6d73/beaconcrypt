-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Per-operation public KEM capability bills for the observed indexed source. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps
open RegistrationNativeKemBeaconFootprint (Kind)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev predicate (kind : Kind) := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind

def Active (kind : Kind) : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain → Prop
  | .inl (.inl (_, query)) => RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active kind query
  | .inl (.inr _) => False
  | .inr _ => kind = .reveal
instance (kind : Kind) : DecidablePred (Active (n := n) (source := source) (KemSK := KemSK) kind) := fun query => by
  rcases query with ((⟨ordinal, low⟩ | (get | post)) | handle) <;> dsimp only [Active] <;> infer_instance

/-- A private observed callback has exactly its existing source bill, and a reveal costs one reveal and no create. -/
theorem query_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (selectedAccept : Nat) (kind : Kind) (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain) :
    (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile (E := E) setup checks selectedAccept query).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) (if Active kind query then 1 else 0) := by
  rcases query with ((⟨ordinal, low⟩ | (get | post)) | handle)
  · unfold RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile
    apply RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.root_bound
    apply RegistrationNativePlatformPublicAdapterLiveFsRootFree.root_observe_bound
    exact RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.low_step setup checks kind low
  · simpa only [RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile,
      RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.root_nonlow, Active,
      RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile,
      RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.Active,
      RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed,
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed, ite_false] using
      RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.query_bound (n := n) (source := source) (E := E) setup checks selectedAccept kind (.inr (.inl get))
  · simpa only [RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile,
      RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.root_nonlow, Active,
      RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile,
      RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.Active,
      RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed,
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed, ite_false] using
      RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.query_bound (n := n) (source := source) (E := E) setup checks selectedAccept kind (.inr (.inr post))
  · cases kind <;> simp [RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile,
      RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveRoot,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile,
      RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile,
      RegistrationNativeKemRouting.route, QueryImpl.compose, Active, predicate,
      RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.predicate,
      RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]

/-- The compiler spends no more capability queries than the internal template's counted operations. -/
theorem program_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (selectedAccept : Nat) (kind : Kind) (work : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP (Active (n := n) (source := source) (KemSK := KemSK) kind) cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile (E := E) setup checks selectedAccept) work).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) cap :=
  bounded.simulateQ_of_step
    (fun query counted => by simpa only [counted, ite_true] using query_bound (n := n) (source := source) (E := E) setup checks selectedAccept kind query)
    (fun query uncounted => by simpa only [uncounted, ite_false] using query_bound (n := n) (source := source) (E := E) setup checks selectedAccept kind query)


def SelectedActive (selected : Nat) : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain → Prop
  | .inr handle => handle = selected
  | _ => False
instance (selected : Nat) : DecidablePred (SelectedActive (n := n) (source := source) (KemSK := KemSK) selected) := fun query => by
  cases query <;> dsimp only [SelectedActive] <;> infer_instance

private theorem selected_reveal (selected : Nat)
    (query : (RegistrationNativeKemInterface.Spec
      (RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) KemSK).Domain)
    (chosen : RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal selected query) :
    predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .reveal query := by
  rcases query with query | (query | key)
  · exact False.elim chosen
  · cases query <;> simp_all [RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal,
      predicate, RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.predicate,
      RegistrationNativeKemCompilerFootprint.predicate]
  · exact False.elim chosen

/-- The compiled route charges a selected reveal exactly when the template asks for that handle. -/
theorem query_selected (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (selectedAccept selected : Nat) (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain) :
    (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile (E := E) setup checks selectedAccept query).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK) selected)
      (if SelectedActive selected query then 1 else 0) := by
  rcases query with ((⟨ordinal, low⟩ | (get | post)) | handle)
  · apply IsQueryBoundP.of_imp (selected_reveal (n := n) (source := source) (E := E) (KemSK := KemSK) selected)
    simpa [SelectedActive, Active, RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active] using
      query_bound (n := n) (source := source) (E := E) setup checks selectedAccept .reveal (.inl (.inl (ordinal, low)))
  · apply IsQueryBoundP.of_imp (selected_reveal (n := n) (source := source) (E := E) (KemSK := KemSK) selected)
    simpa [SelectedActive, Active] using
      query_bound (n := n) (source := source) (E := E) setup checks selectedAccept .reveal (.inl (.inr (.inl get)))
  · apply IsQueryBoundP.of_imp (selected_reveal (n := n) (source := source) (E := E) (KemSK := KemSK) selected)
    simpa [SelectedActive, Active] using
      query_bound (n := n) (source := source) (E := E) setup checks selectedAccept .reveal (.inl (.inr (.inr post)))
  · by_cases same : handle = selected <;> simp [RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile,
      RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveRoot,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile,
      RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile,
      RegistrationNativeKemRouting.route, QueryImpl.compose, SelectedActive,
      RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal, same, isQueryBoundP_query_iff]


/-- A private template that never requests the selected handle compiles to a selected-reveal-free source. -/
theorem program_selected (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (selectedAccept selected : Nat) (work : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP (SelectedActive (n := n) (source := source) (KemSK := KemSK) selected) cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile (E := E) setup checks selectedAccept) work).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK) selected) cap :=
  bounded.simulateQ_of_step
    (fun query counted => by simpa only [counted, ite_true] using query_selected (n := n) (source := source) (E := E) setup checks selectedAccept selected query)
    (fun query uncounted => by simpa only [uncounted, ite_false] using query_selected (n := n) (source := source) (E := E) setup checks selectedAccept selected query)


#guard_full_output_values query_bound includes [
  RegistrationNativePlatformPublicAdapterLiveFsRootFree.root_observe_bound,
  RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.low_step,
  RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.query_bound]
#guard_full_output_values program_bound includes [query_bound]
#guard_full_output_values program_selected includes [query_selected]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.Active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.Active

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.query_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.query_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.SelectedActive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.SelectedActive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.query_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.query_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_selected
