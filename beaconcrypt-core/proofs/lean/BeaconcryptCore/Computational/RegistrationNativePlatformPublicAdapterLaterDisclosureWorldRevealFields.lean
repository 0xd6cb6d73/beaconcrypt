-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowBypass
/-! The root-free environment reveal is exactly the existing common view whenever current classical fields are covered by the archive. This local structural fact uses the checked joint invariant, without assuming a physical source execution or a source output. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal disclose)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment (EA revealA continuationA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow (Covered Inv current baseOf viewJ fields_current)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (JointA)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK P Value Out : Type}

/-- The terminal fields add nothing after the checked coverage invariant: the reveal is the archive plus startup fields. -/
theorem reveal_covered (e : EA n source KemSK P) (covered : Covered e) :
    revealA e = disclose e.archive ∪ baseOf e.created e.start := by
  have terminal := Finset.Subset.trans (fields_current e.created e.entry) covered
  simp only [revealA, RegistrationNativePlatformPublicAdapterArchivalCapture.disclose_append]
  rw [Finset.union_comm (disclose (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields e.created e.start))
    (disclose e.archive)]
  exact Finset.union_eq_left.mpr terminal

/-- Under the existing joint invariant, revealA is precisely the reveal coordinate of the checked common view. -/
theorem reveal_view (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (start : RegistrationNativeKemServerState.State n source) (s : JointA n source KemSK P)
    (invariant : Inv created start s) : revealA s.1 = (viewJ created start s).2 := by
  rw [reveal_covered s.1 invariant.2.2.1, invariant.2.2.2.1, invariant.2.2.2.2]
  rfl

/-- The adaptive post continuation consumes the successful value and exactly the common-view reveal. -/
theorem continuation_view
    (second : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (start : RegistrationNativeKemServerState.State n source) (s : JointA n source KemSK P)
    (invariant : Inv created start s) (value : Value) :
    continuationA second value s.1 = second (.ok value) (viewJ created start s).2 := by
  unfold continuationA
  rw [reveal_view created start s invariant]
  rfl
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.reveal_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.reveal_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.reveal_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.reveal_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.continuation_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldReveal.continuation_view
