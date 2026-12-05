-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer

/-! The stop-zero and stop-`s` instances of the cell service of `LiveFsCellService` and the exact protected-read step on one world.

The stop-zero instance `impl world (fun _ => 0)` plus the coin oracle answers every reveal, including the root reveal; at the production world of root `w` it is `worldZero w`, the cell oracle of the world-zero opacity layer. The stop-`stop` instance `impl world stop` plus coins stops lineage reveals below the per-direction threshold and the root reveal when some threshold is positive. `prot stop` marks exactly these queries (`prot_iff`), the two instances on one world agree on every other query (`stop_agree`, by definition of `impl`), and `stop_world` instantiates the exact step `LiveFsOpacityLayer.stop_exact`: the two instances give every event the same probability, given the two client invariants that no run on which a protected query was asked satisfies the event. No loss term and no further premise is involved. -/

open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (Reply chainAt cellAt lineageImpl)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (track stop_exact)

namespace CellService

/-! ### The stop-zero and stop-`s` instances -/

/-- The coin oracle of the handle client. -/
abbrev coins : QueryImpl unifSpec ProbComp := QueryImpl.id' unifSpec

/-- The world-zero cell oracle of root `w`: the production world of `w` at stop zero, with coins. -/
noncomputable def worldZero (source : FixedHkdfSha512NoSaltSource) (w : RootOutput) : QueryImpl (Spec + unifSpec) ProbComp :=
  impl source (ofRoot source w) (fun _ => 0) + coins

/-- The queries that the stop-`stop` instance stops: lineage reveals below the stop of their direction, and the root reveal when some threshold is positive. -/
def prot (stop : Direction → Nat) : (Spec + unifSpec).Domain → Bool
  | .inl (.reveal d k) => decide (k < stop d)
  | .inl .revealRoot => decide (∃ d, stop d ≠ 0)
  | _ => false

/-- `prot` is exactly the protected-query predicate of the plan. -/
theorem prot_iff (stop : Direction → Nat) (t : (Spec + unifSpec).Domain) :
    prot stop t = true ↔
      (∃ d k, t = .inl (.reveal d k) ∧ k < stop d) ∨ (t = .inl .revealRoot ∧ ∃ d, stop d ≠ 0) := by
  rcases t with (_ | _ | _ | _) | _ <;> simp [prot]

/-- The stop-zero and stop-`stop` instances on one world agree on every unprotected query. -/
theorem stop_agree (source : FixedHkdfSha512NoSaltSource) (world : World) (stop : Direction → Nat) :
    ∀ t, prot stop t = false →
      (impl source world (fun _ => 0) + coins) t = (impl source world stop + coins) t := by
  intro t free
  rcases t with (address | ⟨d, k⟩ | ⟨d, k⟩ | _) | t
  · rfl
  · rfl
  · have above : ¬ k < stop d := by simpa [prot] using free
    simp only [QueryImpl.add_apply_inl, impl, Nat.not_lt_zero, above]
  · have zero : ¬ ∃ d, stop d ≠ 0 := by simpa [prot] using free
    simp only [QueryImpl.add_apply_inl, impl, ne_eq, not_true_eq_false, exists_false, zero]
  · rfl

/-- The exact protected-read step on one world: the stop-zero and stop-`stop` instances give every event the same probability, given the two client invariants (no run on which a protected query was asked satisfies the event). -/
theorem stop_world (source : FixedHkdfSha512NoSaltSource) (world : World) (stop : Direction → Nat) {α : Type}
    (work : OracleComp (Spec + unifSpec) α) (event : α → Bool)
    (zero₀ : Pr{let z ← (simulateQ (track (prot stop) (impl source world (fun _ => 0) + coins)) work).run false}[
      event z.1 = true ∧ z.2 = true] = 0)
    (zeroS : Pr{let z ← (simulateQ (track (prot stop) (impl source world stop + coins)) work).run false}[
      event z.1 = true ∧ z.2 = true] = 0) :
    Pr{let x ← simulateQ (impl source world (fun _ => 0) + coins) work}[event x = true] =
      Pr{let x ← simulateQ (impl source world stop + coins) work}[event x = true] :=
  stop_exact (prot stop) _ _ (stop_agree source world stop) work event zero₀ zeroS

end CellService

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.prot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.prot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.prot_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.prot_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.stop_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.stop_agree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.stop_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.stop_world
