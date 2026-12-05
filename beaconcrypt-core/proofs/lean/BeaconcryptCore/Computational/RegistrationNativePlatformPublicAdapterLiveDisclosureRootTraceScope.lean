-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! Every newly collected root belongs to the actual low callback and its exact opening backend. Existing earlier roots remain private chronological history. The proof uses the collector's actual source support, not root-byte equality or an externally asserted session association. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector (Root Trace record handler enter begin)
variable {n : Nat} {I KemSK E S A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Low := RegistrationNativePlatformPublicAdapterLowSpec.Spec

def Marked (initial : Trace S) (root : Root S) : Prop :=
  root.sourceOrdinal = initial.position ∧ root.callback = initial.active ∧ root.callbackStart = initial.opening

structure Within (initial current : Trace S) : Prop where
  position : current.position = initial.position
  active : current.active = initial.active
  opening : current.opening = initial.opening
  roots : ∀ root ∈ current.roots, root ∈ initial.roots ∨ Marked initial root

private theorem recorded (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (native : S) (initial current : Trace S) (prior : Within initial current) :
    Within initial (record query reply native current) := by
  unfold record
  split
  · constructor
    · exact prior.position
    · exact prior.active
    · exact prior.opening
    · intro root present
      rcases List.mem_append.mp present with earlier | latest
      · exact prior.roots root earlier
      · have same := List.mem_singleton.mp latest
        subst root
        exact Or.inr ⟨prior.position, prior.active, prior.opening⟩
  · exact prior

/-- Every root appended during arbitrary native/root execution keeps its exact current outer callback and opening state. -/
theorem program
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (before : S × Trace S) (result : A × (S × Trace S))
    (supported : result ∈ support ((simulateQ (handler implementation) work).run before)) : Within before.2 result.2.2 := by
  apply PqxdhRecordLiftFlat.support_keep_oracle (handler implementation)
    (fun current => Within before.2 current.2) _ work before _ result supported
  · intro query current prior actual called
    simp only [handler, StateT.run, support_map, Set.mem_image] at called
    obtain ⟨inner, _source, same⟩ := called
    cases same
    exact recorded query inner.1 current.1 before.2 current.2 prior
  · exact ⟨rfl, rfl, rfl, fun _ present => Or.inl present⟩

/-- A new root hit in an actual low callback has that callback's real ordinal/command and actual opening backend, even if later publication or token retention fails. -/
theorem low_root (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : Low.Domain) (before : S × Trace S) (result : Low.Range query × (S × Trace S))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks implementation query).run before))
    (root : Root S) (present : root ∈ result.2.2.roots) (new : root ∉ before.2.roots) :
    root.sourceOrdinal = before.2.position + 1 ∧ root.callback = some query ∧ root.callbackStart = some before.1 := by
  have actual := program implementation (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query)
    (before.1, enter query before.1 before.2) result supported
  rcases actual.roots root present with earlier | reached
  · exact (new earlier).elim
  · exact reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope.low_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope.low_root
