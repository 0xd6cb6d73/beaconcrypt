-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopWorld
/-! The complete two-direction cell syntax is translated to a selected single lineage plus the fixed opposite lineage, original root reply and unchanged other oracles. These fixed-world definitions make no sampler-order claim. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (CellSpec Reply lineageImpl)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (Context worldOf)

/-- The other of the two original sending directions. -/
def opposite : Direction → Direction
  | .serverToBeacon => .beaconToServer
  | .beaconToServer => .serverToBeacon

/-- The opposite service belongs to a different original direction. -/
theorem opposite_ne (direction : Direction) : opposite direction ≠ direction := by
  cases direction <;> decide

/-- Every nonselected direction is exactly the original opposite direction. -/
theorem eq_opposite {direction other : Direction} (different : other ≠ direction) : other = opposite direction := by
  cases direction <;> cases other <;> simp_all [opposite]

/-- The original root reveal has the same reply type as the original cell read. -/
def rootSpec : OracleSpec Unit := fun _ => Reply

open Classical in
/-- Root reveals retain the exact original stop test and root bytes. -/
noncomputable def rootImpl (root : RootOutput) (stop : Direction → Nat) : QueryImpl rootSpec ProbComp :=
  fun _ => pure (if ∃ direction, stop direction ≠ 0 then Reply.stopped else Reply.value root)

variable {ι : Type} {Other : OracleSpec ι}

/-- All nonselected services depend only on the fixed original root/opposite context and original stop. -/
noncomputable def otherImpl (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (context : Context) (stop : Direction → Nat) (other : QueryImpl Other ProbComp) :
    QueryImpl (CellSpec + (rootSpec + Other)) ProbComp :=
  lineageImpl source context.2.1 context.2.2 (stop (opposite direction)) + (rootImpl context.1 stop + other)

/-- Translate every known, selected/opposite step/read, root and other request without changing its reply. -/
def route (direction : Direction) : QueryImpl (CellService.Spec + Other)
    (OracleComp (CellSpec + (CellSpec + (rootSpec + Other))))
  | .inl (.known address) => (CellSpec + (CellSpec + (rootSpec + Other))).query (.inl (.known address))
  | .inl (.step selected index) =>
    if selected = direction then (CellSpec + (CellSpec + (rootSpec + Other))).query (.inl (.step index))
    else (CellSpec + (CellSpec + (rootSpec + Other))).query (.inr (.inl (.step index)))
  | .inl (.reveal selected index) =>
    if selected = direction then (CellSpec + (CellSpec + (rootSpec + Other))).query (.inl (.reveal index))
    else (CellSpec + (CellSpec + (rootSpec + Other))).query (.inr (.inl (.reveal index)))
  | .inl .revealRoot => (CellSpec + (CellSpec + (rootSpec + Other))).query (.inr (.inr (.inl ())))
  | .inr query => (CellSpec + (CellSpec + (rootSpec + Other))).query (.inr (.inr (.inr query)))

/-- Every translated request has exactly its original fixed-world reply, for every selected eager list. -/
theorem route_query (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (context : Context) (start : RootOutput) (cells : List FullOutput) (stop : Direction → Nat)
    (other : QueryImpl Other ProbComp) (query : (CellService.Spec + Other).Domain) :
    simulateQ (lineageImpl source start cells (stop direction) + otherImpl source direction context stop other)
      (route direction query) = (CellService.impl source (worldOf direction context start cells) stop + other) query := by
  rcases query with query | query
  · cases query with
    | known address =>
      exact QueryImpl.simulateQ_add_query_left
        (lineageImpl source start cells (stop direction))
        (otherImpl source direction context stop other) (.known address)
    | step selected index =>
      by_cases same : selected = direction
      · subst selected
        cases direction <;>
          exact QueryImpl.simulateQ_add_query_left (spec₁' := CellSpec)
            (spec₂' := CellSpec + (rootSpec + Other)) _ _ (.step index)
      · have atOpposite := eq_opposite same
        subst selected
        cases direction <;>
          exact QueryImpl.simulateQ_add_query_right (spec₁' := CellSpec)
            (spec₂' := CellSpec + (rootSpec + Other)) _ _ (.inl (.step index))
    | reveal selected index =>
      by_cases same : selected = direction
      · subst selected
        cases direction <;>
          exact QueryImpl.simulateQ_add_query_left (spec₁' := CellSpec)
            (spec₂' := CellSpec + (rootSpec + Other)) _ _ (.reveal index)
      · have atOpposite := eq_opposite same
        subst selected
        cases direction <;>
          exact QueryImpl.simulateQ_add_query_right (spec₁' := CellSpec)
            (spec₂' := CellSpec + (rootSpec + Other)) _ _ (.inl (.reveal index))
    | revealRoot =>
      exact QueryImpl.simulateQ_add_query_right
        (lineageImpl source start cells (stop direction))
        (otherImpl source direction context stop other) (.inr (.inl ()))
  · simp [route, otherImpl]

/-- Translation preserves the complete original result distribution for every program and eager selected list. -/
theorem route_run {α : Type} (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (context : Context) (start : RootOutput) (cells : List FullOutput) (stop : Direction → Nat)
    (other : QueryImpl Other ProbComp) (work : OracleComp (CellService.Spec + Other) α) :
    simulateQ (lineageImpl source start cells (stop direction) + otherImpl source direction context stop other)
      (simulateQ (route direction) work) =
    simulateQ (CellService.impl source (worldOf direction context start cells) stop + other) work := by
  rw [← QueryImpl.simulateQ_compose]
  apply congrArg (fun implementation => simulateQ implementation work)
  funext query
  exact route_query source direction context start cells stop other query

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.opposite' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.opposite

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.opposite_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.opposite_ne

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.eq_opposite' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.eq_opposite

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.rootSpec' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.rootSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.rootImpl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.rootImpl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.otherImpl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.otherImpl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.route' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.route

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.route_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.route_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.route_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.route_run
