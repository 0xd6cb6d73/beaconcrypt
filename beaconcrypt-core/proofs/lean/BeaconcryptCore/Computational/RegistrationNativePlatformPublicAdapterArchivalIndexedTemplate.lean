-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily
/-! The existing before-boundary Native read supplies the actual parsed-Accept ordinal as private compiler metadata. The exact callback capture, normalized reveal and adaptive post client are unchanged after metadata erasure. No new Native read or counter relation is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal disclose)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Low := RegistrationNativePlatformPublicAdapterLowSpec.Spec
abbrev IndexedLow : OracleSpec (Nat × Low.Domain) := fun query => Low.Range query.2
abbrev Get := RegistrationNativePlatformPublicAdapterArchivalWordClient.GetSpec (n := n) (source := source)
abbrev Post := RegistrationNativePlatformPublicAdapterArchivalPost.Spec
abbrev Spec := IndexedLow + (Get (n := n) (source := source) + Post)
abbrev OldSpec := RegistrationNativePlatformPublicAdapterArchivalWordClient.Spec (n := n) (source := source)

def forget : QueryImpl (Spec (n := n) (source := source)) (OracleComp (OldSpec (n := n) (source := source)))
  | .inl query => (OldSpec (n := n) (source := source)).query (.inl query.2)
  | .inr query => (OldSpec (n := n) (source := source)).query (.inr query)

noncomputable def annotated (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) :
    QueryImpl Low (StateT Archive (OracleComp (Spec (n := n) (source := source)))) := fun query past => do
  let before ← (Spec (n := n) (source := source)).query (.inr (.inl ()))
  let reply ← (Spec (n := n) (source := source)).query (.inl (before.parsedAccepts, query))
  let after ← (Spec (n := n) (source := source)).query (.inr (.inl ()))
  pure (reply, past ++ RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created before ++
    (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created after ++
      RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral after))

private theorem annotated_forget (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (query : Low.Domain) (past : Archive) :
    simulateQ forget ((annotated (n := n) (source := source) created query).run past) =
      (RegistrationNativePlatformPublicAdapterArchivalWordClient.annotated created query).run past := by
  simp only [annotated, RegistrationNativePlatformPublicAdapterArchivalWordClient.annotated, StateT.run,
    simulateQ_bind, simulateQ_spec_query, forget, simulateQ_pure]
  rfl

/-- Every adaptive low callback uses the same actual capture and two existing boundary reads after erasing only its private ordinal metadata. -/
theorem annotated_program_forget (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (first : OracleComp Low Value) (past : Archive) :
    simulateQ forget ((simulateQ (annotated (n := n) (source := source) created) first).run past) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordClient.annotated created) first).run past :=
  simulateQ_StateT_compose (annotated created) forget
    (RegistrationNativePlatformPublicAdapterArchivalWordClient.annotated created) (annotated_forget created) first past

noncomputable def post : QueryImpl Post (OracleComp (Spec (n := n) (source := source))) :=
  fun query => (Spec (n := n) (source := source)).query (.inr (.inr query))

private theorem post_forget (work : OracleComp Post Value) :
    simulateQ (forget (n := n) (source := source)) (simulateQ post work) =
      simulateQ RegistrationNativePlatformPublicAdapterArchivalWordClient.post work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, post, forget, RegistrationNativePlatformPublicAdapterArchivalWordClient.post, ih]

noncomputable def program (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (initial : RegistrationNativeKemServerState.State n source) (past : Archive) (first : OracleComp Low Value)
    (after : RustM Value → Reveal → OracleComp Post Bool) : OracleComp (Spec (n := n) (source := source)) Bool := do
  let result ← (simulateQ (annotated created) first).run past
  let terminal ← (Spec (n := n) (source := source)).query (.inr (.inl ()))
  simulateQ post (after (.ok result.1) (disclose
    (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created initial ++ result.2 ++
      RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created terminal)))

/-- The complete indexed template erases exactly to the original first/capture/normalized-reveal/adaptive-post client. No run, archive or ordinal equality premise is needed. -/
theorem program_forget (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (initial : RegistrationNativeKemServerState.State n source) (past : Archive) (first : OracleComp Low Value)
    (after : RustM Value → Reveal → OracleComp Post Bool) :
    simulateQ forget (program created initial past first after) =
      RegistrationNativePlatformPublicAdapterArchivalWordClient.program created initial past first after := by
  simp only [program, RegistrationNativePlatformPublicAdapterArchivalWordClient.program,
    simulateQ_bind, simulateQ_spec_query, forget, annotated_program_forget, post_forget]
  rfl

/-- Metadata erasure retains the exact current actual archival source client and all original source callback semantics. -/
theorem program_actual (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (initial : RegistrationNativeKemServerState.State n source)
    (past : Archive) (first : OracleComp Low Value) (after : RustM Value → Reveal → OracleComp Post Bool) :
    simulateQ ((RegistrationNativePlatformPublicAdapterArchivalWordClient.actual (E := E) setup checks) ∘ₛ forget)
      (program created initial past first after) =
      RegistrationNativePlatformPublicAdapterArchivalRootClient.client setup checks created initial past first after := by
  rw [QueryImpl.simulateQ_compose, program_forget, RegistrationNativePlatformPublicAdapterArchivalWordClient.program_actual]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated_program_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated_program_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program_actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate
