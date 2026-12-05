-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellService
/-! A retained first cell fixes every following lineage chain independently of the initial hidden chain. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt cellAt)

/-- Chains strictly after a retained first cell do not use the discarded start. -/
theorem chain_after_first (source : FixedHkdfSha512NoSaltSource) (left right : RootOutput)
    (first : FullOutput) (rest : List FullOutput) (index : Nat) :
    chainAt source left (first :: rest) (index + 1) =
      chainAt source right (first :: rest) (index + 1) := by
  induction index with
  | zero => rfl
  | succ index previous =>
    exact congrArg (fun value => nextChain ((first :: rest).getD (index + 1)
      (RawCtxFullPreimageTester.production source value))) previous

/-- Every material cell at or after the retained first cell is start-independent. -/
theorem cell_after_first (source : FixedHkdfSha512NoSaltSource) (left right : RootOutput)
    (first : FullOutput) (rest : List FullOutput) (index : Nat) :
    cellAt source left (first :: rest) index = cellAt source right (first :: rest) index := by
  cases index with
  | zero => rfl
  | succ index =>
    exact congrArg (fun value => (first :: rest).getD (index + 1)
      (RawCtxFullPreimageTester.production source value))
      (chain_after_first source left right first rest index)

open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (World impl)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Replace only the unavailable initial chain of the selected lineage. -/
def withStart (world : World) (direction : Direction) (value : RootOutput) : World :=
  ⟨world.root, Function.update world.start direction value, world.cells⟩

/-- With cell zero retained and chain zero stopped, the actual service does not use that chain. -/
theorem impl_first_start (source : FixedHkdfSha512NoSaltSource) (world : World)
    (direction : Direction) (value : RootOutput) (first : FullOutput) (rest : List FullOutput)
    (present : world.cells direction = first :: rest) (stop : Direction → Nat)
    (hidden : 0 < stop direction) :
    impl source world stop = impl source (withStart world direction value) stop := by
  funext query
  cases query with
  | known address => rfl
  | step other index =>
    change (pure _ : ProbComp Material) = pure _
    by_cases same : other = direction
    · subst other
      simpa only [impl, withStart, Function.update_self, present] using
        congrArg (fun output => (pure (material output) : ProbComp Material))
          (cell_after_first source (world.start direction) value first rest index)
    · simp only [withStart, Function.update_of_ne same]
  | reveal other index =>
    change (pure _ : ProbComp RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.Reply) = pure _
    by_cases same : other = direction
    · subst other
      cases index with
      | zero => simp only [hidden, ↓reduceIte]
      | succ index =>
        simp only [withStart, Function.update_self, present]
        rw [chain_after_first source (world.start direction) value first rest index]
    · simp only [withStart, Function.update_of_ne same]
  | revealRoot => rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop





/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.chain_after_first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.chain_after_first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.cell_after_first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.cell_after_first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.withStart' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.withStart

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.impl_first_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.impl_first_start
