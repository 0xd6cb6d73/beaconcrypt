-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemoSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore
/-! Live one-use token references are associated with the same actual private root memo. Taking or retaining a token preserves that association, and a later coherent root lookup cannot change the native restoration of any older live token. This does not impose input/root injectivity or make the private restoration an observer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Server)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (State)
variable {World : Type} {n : Nat}

def Referenced (memo : State)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World) : Prop :=
  ∀ ready, some ready ∈ before.sessions → ready.reference ∈ memo.used

/-- Successful or refused native retention retains only references already recorded by the same root memo. -/
theorem retain (memo : State) (ready : Server)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (result : RustM (Option Nat × RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World))
    (prior : Referenced memo before) (recorded : ready.reference ∈ memo.used)
    (retained : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready before = result) :
    match result with | .ok (_, after) => Referenced memo after | _ => True := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain at retained
  split at retained
  · cases retained; trivial
  · cases retained; trivial
  · cases retained; exact prior
  · cases retained
    intro previous present
    rcases List.mem_append.mp present with old | fresh
    · exact prior previous old
    · have same : previous = ready := Option.some.inj (List.mem_singleton.mp fresh)
      exact same.symm ▸ recorded

/-- Taking the literal one-use handle returns only a recorded reference and preserves association for every remaining live token. -/
theorem take (memo : State) (handle : Nat)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (prior : Referenced memo before) :
    Referenced memo (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).2 ∧
      ∀ ready, (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).1 = some ready →
        ready.reference ∈ memo.used := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take
  split
  · refine ⟨prior, ?_⟩
    intro _ impossible
    cases impossible
  · refine ⟨prior, ?_⟩
    intro _ impossible
    cases impossible
  · rename_i ready found
    constructor
    · intro previous present
      rcases List.mem_or_eq_of_mem_set present with old | impossible
      · exact prior previous old
      · cases impossible
    · intro previous same
      cases same
      exact prior ready (List.mem_of_getElem? found)

/-- Preserving the values of previously recorded references preserves the entire native token restoration, with the same unrelated World renderer. -/
theorem restore (beforeMemo afterMemo : State)
    (render : World → RegistrationServerRootCompiler.Local n)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (prior : Referenced beforeMemo before)
    (stable : ∀ key, key ∈ beforeMemo.used → afterMemo.roots key = beforeMemo.roots key) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore afterMemo.roots render before =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore beforeMemo.roots render before := by
  have sessions : before.sessions.map (Option.map (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token afterMemo.roots)) =
      before.sessions.map (Option.map (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token beforeMemo.roots)) := by
    apply List.map_congr_left
    intro entry present
    cases entry with
    | none => rfl
    | some ready =>
      simp only [Option.map_some, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native,
        stable ready.reference (prior ready present)]
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, sessions]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.take' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.take

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.restore
