-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCoupling
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedSelection
/-! Program-level KEM-first window on the real archival execution. The indexed archival template (`ArchivalIndexedTemplate.program`) wraps every Low callback between two Native reads and annotates it with the parsed-accept counter of the first read; `ArchivalIndexedEarly.compile setup checks a` exposes exactly the callbacks annotated with `a` to the challenge channel. Under the real implementation (`ArchivalIndexedReal.implementation` with the actual archival service and extractor), counted with `KemTargetRoutingCounting.counted`, this module proves that every supported run of the whole template, and in particular of `ArchivalIndexedSelection.program` for every selected Accept ordinal, issues at most one challenge-channel query.

The argument is a potential argument with potential `[counter ≤ a]`. A Native read returns the masked current client and changes neither the counter nor the challenge count (`get_step`). For a Low callback, `KemTargetRoutingCoupling.low_coupling` bounds the challenge count by the counter increase and `KemTargetRoutingWindow.compile_challenges` bounds it by one, and by zero outside the window. Because the annotation is the counter read just before the callback, a challenge raises the counter past `a` and the potential drops from one to zero (`block`). The terminal read and the adaptive post queries never reach the challenge channel. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingComposition
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterKemTargetRouting (Challenged)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingCounting (counted counted_support counted_bound)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow (WindowAccept LowAccept)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Routed" => RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.RootAmbient (n := n) (source := source) (E := E)
local notation "Client" => RegistrationNativeKemServerState.State n source
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "Template" => RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := source)

private def potential (selectedAccept : Nat) (state : (((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) : Nat :=
  if state.1.1.1.parsedAccepts ≤ selectedAccept then 1 else 0

private theorem low_compiled (setup : Setup base KemSK) (checks : Checks) (selectedAccept ordinal : Nat) (query : (Low).Domain) :
    RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) setup checks
      selectedAccept (.inl (ordinal, query)) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK)
        (decide (ordinal = selectedAccept)))
        (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free (n := n) (source := source) (E := E) setup checks query) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed,
    RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root, QueryImpl.compose,
    RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterArchivalWordClient.actual]

private theorem annotated_run (archived : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (query : (Low).Domain) (past : Archive) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := source) archived query).run past = (do
      let before ← (Template).query (.inr (.inl ()))
      let reply ← (Template).query (.inl (before.parsedAccepts, query))
      let after ← (Template).query (.inr (.inl ()))
      pure (reply, past ++ RegistrationNativePlatformPublicAdapterArchivalKemFields.fields archived before ++
        (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields archived after ++
          RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral after))) := rfl

private theorem mask_accepts (client : Client) : (RegistrationNativeKemServerState.mask client).parsedAccepts = client.parsedAccepts := rfl

private theorem post_window (selectedAccept : Nat) (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.post (n := n) (source := source)) work).IsQueryBoundP
      (WindowAccept (n := n) (source := source) selectedAccept) 0 :=
  RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ work 0 (isQueryBoundP_false _ _) (fun query => by
    simp [RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.post, isQueryBoundP_query_iff, WindowAccept])

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

local notation "service" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService (n := n) setup checks
  RegistrationNativeConcreteCodec.wire route representation created credential view failure allocation reserveRegistration reservePeer
  reserveFrame erased helper writer

local notation "countedReal" => counted (Challenged (ambient := Routed) (KemSK := KemSK))
  (RegistrationNativePlatformPublicAdapterArchivalIndexedReal.implementation (n := n) (source := source) (E := E) (P := P)
    setup service (PqxdhJointDhExtractFamily.actualExtract setup.hmac))

local notation "compiled" => RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile (n := n) (source := source) (E := E)
  (KemSK := KemSK) setup checks

private theorem get_step (selectedAccept : Nat) (client : Client) (previous : P) (book : Book) (pool : PqxdhLiveKemBirth.Pool KemSK)
    (count : Nat) :
    (simulateQ countedReal (compiled selectedAccept (.inr (.inl ())))).run ((((client, previous), book), pool), count) =
      pure (RegistrationNativeKemServerState.mask client,
        ((((RegistrationNativeKemServerState.mask client, previous), book), pool), count)) := by
  simp [RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root,
    RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed, QueryImpl.compose,
    RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, RegistrationNativePlatformPublicAdapterArchivalWordClient.actual,
    RegistrationNativePlatformPublicAdapterArchivalRootClient.get, RegistrationNativeKemServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile,
    RegistrationNativeKemRouting.route, counted, RegistrationNativePlatformPublicAdapterArchivalIndexedReal.implementation,
    RegistrationNativePlatformPublicAdapterArchivalIndexedReal.other, RegistrationNativeKemInterface.source,
    RegistrationNativeKemRouting.publicAmbient, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.other,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService, RegistrationNativeKemServerInterface.other,
    StateT.run, Challenged]

private theorem get_any (selectedAccept : Nat) (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat) :
    (simulateQ countedReal (compiled selectedAccept (.inr (.inl ())))).run before =
      pure (RegistrationNativeKemServerState.mask before.1.1.1.1,
        ((((RegistrationNativeKemServerState.mask before.1.1.1.1, before.1.1.1.2), before.1.1.2), before.1.2), before.2)) := by
  rcases before with ⟨⟨⟨⟨client, previous⟩, book⟩, pool⟩, count⟩
  exact get_step setup checks route representation created credential view failure allocation reserveRegistration reservePeer
    reserveFrame erased helper writer selectedAccept client previous book pool count

private theorem block (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (selectedAccept : Nat)
    (archived : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (query : (Low).Domain) (past : Archive)
    (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)
    (result : ((Low).Range query × Archive) × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((simulateQ (countedReal ∘ₛ compiled selectedAccept)
      ((RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := source) archived query).run past)).run before)) :
    result.2.2 + potential selectedAccept result.2.1 ≤ before.2 + potential selectedAccept before.1 := by
  rcases before with ⟨⟨⟨⟨client, previous⟩, book⟩, pool⟩, count⟩
  rw [annotated_run] at supported
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, QueryImpl.apply_compose, StateT.run_bind,
    get_any setup checks route representation created credential view failure allocation reserveRegistration reservePeer
    reserveFrame erased helper writer, pure_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at supported
  obtain ⟨middle, reached, rfl⟩ := supported
  have bound := counted_bound _ _ _ _
    (RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.compile_challenges (n := n) (source := source) (E := E) (KemSK := KemSK)
      setup checks selectedAccept (.inl ((RegistrationNativeKemServerState.mask client).parsedAccepts, query))) _ middle reached
  rw [low_compiled] at reached
  have coupling := RegistrationNativePlatformPublicAdapterKemTargetRoutingCoupling.low_coupling setup checks route representation created
    credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer correct _ query _ rfl middle reached
  simp only [potential, mask_accepts] at coupling bound ⊢
  by_cases window : client.parsedAccepts = selectedAccept ∧ LowAccept query
  · simp only [WindowAccept, window, and_self, ite_true] at bound
    split_ifs <;> omega
  · simp only [WindowAccept, window, ite_false, Nat.add_zero] at bound
    split_ifs <;> omega

private theorem first_potential (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (selectedAccept : Nat)
    (archived : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (first : OracleComp (Low) Value) :
    ∀ (past : Archive) (before : ((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)
      (result : (Value × Archive) × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat)),
      result ∈ support ((simulateQ (countedReal ∘ₛ compiled selectedAccept)
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := source) archived) first).run past)).run before) →
      result.2.2 + potential selectedAccept result.2.1 ≤ before.2 + potential selectedAccept before.1 := by
  induction first using OracleComp.inductionOn with
  | pure value =>
    intro past before result supported
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst supported
    exact le_refl _
  | query_bind query next ih =>
    intro past before result supported
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind,
      mem_support_bind_iff] at supported
    obtain ⟨middle, reached, rest⟩ := supported
    have head := block setup checks route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer correct selectedAccept archived query past before middle reached
    have tail := ih middle.1.1 middle.1.2 middle.2 result rest
    omega

/-- Program-level KEM-first window on the counted real archival execution: for every selected ordinal, every supported run of the complete indexed archival template (first phase with capture, terminal Native read and adaptive post phase), started with challenge count zero from any state, issues at most one challenge-channel query. -/
theorem template_challenges (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (selectedAccept : Nat)
    (archived : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : Client) (past : Archive) (first : OracleComp (Low) Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (before : (((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK)
    (result : Bool × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((simulateQ countedReal (simulateQ (compiled selectedAccept)
      (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program archived initial past first after))).run (before, 0))) :
    result.2.2 ≤ 1 := by
  rw [← QueryImpl.simulateQ_compose] at supported
  unfold RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program at supported
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, reached, rest⟩ := supported
  have head := first_potential setup checks route representation created credential view failure allocation reserveRegistration reservePeer
    reserveFrame erased helper writer correct selectedAccept archived first past (before, 0) middle reached
  rw [QueryImpl.simulateQ_compose] at rest
  refine (counted_bound _ _ _ 0 ?_ middle.2 result rest).trans ?_
  · refine RawCtxSourceOpen.simulate_bound _ (WindowAccept (n := n) (source := source) selectedAccept) _ _ 0 ?_
      (RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.compile_challenges (n := n) (source := source) (E := E) (KemSK := KemSK)
        setup checks selectedAccept)
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (fun impossible => impossible), fun terminal => by
      simpa [WindowAccept] using post_window (n := n) (source := source) selectedAccept _⟩
  · simp only [potential] at head
    split_ifs at head <;> omega

/-- The archival KEM-first selection (`ArchivalIndexedSelection.program`) for every public budget and every selected Accept ordinal issues at most one challenge-channel query on every supported counted real run; erasing the counter (`KemTargetRoutingCounting.counted_project`) gives exactly the real run used by `ArchivalIndexedSelection.real`. -/
theorem program_challenges (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (budget : PqxdhDeploymentInterface.Budget) (past : Archive) (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (before : (((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK)
    (result : Bool × (((((Client) × P) × Book) × PqxdhLiveKemBirth.Pool KemSK) × Nat))
    (supported : result ∈ support ((simulateQ countedReal
      (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.program (E := E) setup checks bounds mode first after budget past initial
        selectedAccept)).run (before, 0))) :
    result.2.2 ≤ 1 :=
  template_challenges setup checks route representation created credential view failure allocation reserveRegistration reservePeer
    reserveFrame erased helper writer correct selectedAccept.val initial.created (RegistrationNativeKemServerState.project initial.state) past
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after initial.public)
    before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingComposition

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingComposition.template_challenges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingComposition.template_challenges

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingComposition.program_challenges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingComposition.program_challenges
