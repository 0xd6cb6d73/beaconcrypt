-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootReferenceLeaf
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource
/-! Fixed-label callback observations contain only symbolic references and reproduce the literal optional root replies privately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (State Valid)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback (callback render)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)

abbrev Trace := List (Option Key)
def Used (memo : State) (trace : Trace) : Prop := ∀ key, some key ∈ trace → key ∈ memo.used

def raw (memo : State) (trace : Trace) : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs :=
  toObs (fun key => (⟨memo.roots key⟩ : ratchet.RatchetChain)) trace

/-- This internal observer stores references only, appending None for a fixed request that refuses. -/
noncomputable def handler (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word) :
    StateT (State × Trace) ProbComp (Option Key) := fun before =>
  (fun result => (result.1, (result.2, if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
      then before.2 ++ [result.1] else before.2))) <$> (callback hmac request word).run before.1

/-- Forgetting private observation references leaves the exact existing presence-only root-reference service. -/
theorem handler_forget (hmac : HmacSha512) (pending : agreement.RootKdfPending) (word : Word) (before : State × Trace) :
    (fun result => (result.1.isSome, result.2.1)) <$>
      (handler hmac (RegistrationNativePlatformPublicAdapterArchivalRootReference.request pending) word).run before =
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source hmac (pending, word)).run before.1 := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request pending)
  · simp only [handler, StateT.run, callback, admitted, ↓reduceIte, Functor.map_map,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source,
      RegistrationNativePlatformPublicAdapterArchivalRootReference.key, Option.isSome_some]
  · simp only [handler, StateT.run, callback, admitted, ↓reduceIte, map_pure,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoSource.source, Option.isSome_none]

#guard_full_output_values handler includes [callback]

/-- Existing observations interpret identically when all previously observed references keep their memo value. -/
theorem raw_stable (before after : State) (trace : Trace) (used : Used before trace)
    (stable : ∀ key, key ∈ before.used → after.roots key = before.roots key) : raw after trace = raw before trace := by
  unfold raw toObs
  apply List.map_congr_left
  intro entry present
  cases entry with
  | none => rfl
  | some key => simp only [stable key (used key present)]

/-- A supported callback preserves every earlier observation and records only references present in the reached memo. -/
theorem handler_invariant (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word)
    (before : State × Trace) (result : Option Key × (State × Trace))
    (valid : Valid hmac before.1) (used : Used before.1 before.2)
    (supported : result ∈ support ((handler hmac request word).run before)) : Valid hmac result.2.1 ∧ Used result.2.1 result.2.2 := by
  simp only [handler, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  have kept := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_keeps hmac request word before.1 actual valid called
  have added := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_used hmac request word before.1 actual called
  refine ⟨kept.1, ?_⟩
  intro key present
  by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
  · simp only [fixed, ↓reduceIte, List.mem_append, List.mem_singleton] at present
    rcases present with old | new
    · exact (kept.2 key (used key old)).1
    · exact added key new.symm
  · simp only [fixed, ↓reduceIte] at present
    exact (kept.2 key (used key present)).1

/-- Private interpretation of the reference observer gives the exact actual root reply, cache and fixed-label observation suffix. -/
theorem handler_source (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word)
    (before : State × Trace) (valid : Valid hmac before.1) (used : Used before.1 before.2) :
    (fun result => (render (result.1, result.2.1), (result.2.1.cache, raw result.2.1 result.2.2))) <$>
      (handler hmac request word).run before =
    (fun result => (result.1, (result.2, if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
      then raw before.1 before.2 ++ [result.1] else raw before.1 before.2))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.root hmac (request, word)).run before.1.cache := by
  simp only [handler, StateT.run, Functor.map_map]
  calc
    _ = (fun result => (render result, (result.2.cache, if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
          then raw before.1 before.2 ++ [render result] else raw before.1 before.2))) <$> (callback hmac request word).run before.1 := by
      apply PqxdhDeploymentEnvironmentReal.map_congr_support
      intro result supported
      have kept := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_keeps hmac request word before.1 result valid supported
      have stable := raw_stable before.1 result.2 before.2 used (fun key present => (kept.2 key present).2)
      by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
      · have appended : raw result.2 (before.2 ++ [result.1]) = raw result.2 before.2 ++ [render result] := by
          rcases result with ⟨reply, memo⟩
          cases reply <;> simp [raw, toObs, render]
        simp only [fixed, ↓reduceIte, appended, stable]
      · simp [fixed, stable]
    _ = _ := by
      have eq := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_source hmac request word before.1
      simp only [StateT.run] at eq
      rw [← eq]
      simp only [StateT.run, Functor.map_map]

/-- Every adaptive reference-only callback program preserves memo coherence and the complete observation-reference invariant. -/
theorem program_invariant {Value : Type} (hmac : HmacSha512)
    (work : OracleComp ((agreement.RootKdfRequest × Word) →ₒ Option Key) Value)
    (before : State × Trace) (result : Value × (State × Trace))
    (valid : Valid hmac before.1) (used : Used before.1 before.2)
    (supported : result ∈ support ((simulateQ (fun (selected : agreement.RootKdfRequest × Word) => handler hmac selected.1 selected.2) work).run before)) :
    Valid hmac result.2.1 ∧ Used result.2.1 result.2.2 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (fun (selected : agreement.RootKdfRequest × Word) => handler hmac selected.1 selected.2)
    (fun current => Valid hmac current.1 ∧ Used current.1 current.2)
    (fun selected current prior reached called => handler_invariant hmac selected.1 selected.2 current reached prior.1 prior.2 called)
    work before ⟨valid, used⟩ result supported

#guard_full_output_values program_invariant includes [handler_invariant]

#guard_full_output_values handler_source includes [raw_stable, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_keeps,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_source]

#guard_full_output_values handler_invariant includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_keeps,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootCallback.callback_used]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Used' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Used


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.raw


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler_forget


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.raw_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.raw_stable


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler_invariant


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.handler_source


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.program_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.program_invariant
