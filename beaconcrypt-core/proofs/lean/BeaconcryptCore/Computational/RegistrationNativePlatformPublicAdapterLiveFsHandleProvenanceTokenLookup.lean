-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceTokenTransport
/-! One-use token consumption keeps every surviving ready value at the same list index. Fresh retention appends one new slot and cannot alias any preceding slot. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

theorem take_survivor {World : Type} (taken : Nat)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (slot : Nat) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (live : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take taken before).2.sessions[slot]? = some (some ready)) :
    before.sessions[slot]? = some (some ready) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take at live
  split at live
  · exact live
  · exact live
  · rename_i selected found
    by_cases same : taken = slot
    · subst slot
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1] at live
      cases live
    · rw [List.getElem?_set_ne same] at live
      exact live

theorem append_slot {Value : Type} (before : List (Option Value)) (fresh : Value)
    (slot : Nat) (ready : Value) (live : (before ++ [some fresh])[slot]? = some (some ready)) :
    (slot < before.length ∧ before[slot]? = some (some ready)) ∨ (slot = before.length ∧ ready = fresh) := by
  by_cases earlier : slot < before.length
  · rw [List.getElem?_append_left earlier] at live
    exact Or.inl ⟨earlier, live⟩
  · have within := (List.getElem?_eq_some_iff.mp live).1
    rw [List.length_append, List.length_singleton] at within
    have exactIndex : slot = before.length := by omega
    subst slot
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at live
    simp only [List.getElem?_cons_zero, Option.some.injEq] at live
    exact Or.inr ⟨rfl, live.symm⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.take_survivor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.take_survivor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.append_slot' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.append_slot
