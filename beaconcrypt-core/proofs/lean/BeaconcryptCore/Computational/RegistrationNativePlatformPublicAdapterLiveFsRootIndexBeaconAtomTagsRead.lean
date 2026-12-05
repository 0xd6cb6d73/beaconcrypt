-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient
/-! Every actual live read retains the client ledger, root table and captured snapshots; only history and the stop flag can change. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG readG readK)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}
theorem read_fields {Root ObsT : Type} (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (s : StateG Root source KemSK) (y) (hy : y ∈ support ((readG (ObsT := ObsT) refused request).run s)) :
    y.2.ledger = s.ledger ∧ y.2.roots = s.roots ∧ y.2.snapshots = s.snapshots := by
  simp only [readG, StateT.run, mem_support_bind_iff] at hy
  obtain ⟨decided, -, hy⟩ := hy
  cases decided with
  | policy => simp only [readK, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl, rfl⟩
  | stopped => simp only [readK, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl, rfl⟩
  | value reply => simp only [readK, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl, rfl⟩
  | kem handle =>
    simp only [readK] at hy
    cases handle with
    | none =>
      simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨rfl, rfl, rfl⟩
    | some handle =>
      dsimp only at hy
      by_cases same : refused = some handle
      · rw [ite_eq_left same] at hy
        simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨rfl, rfl, rfl⟩
      · rw [ite_eq_right same, mem_support_bind_iff] at hy
        obtain ⟨reply, -, hy⟩ := hy
        rw [support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨rfl, rfl, rfl⟩


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.read_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.read_fields
