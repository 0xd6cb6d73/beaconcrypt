-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomTagsWord
/-! Initial dispatch token witnesses follow the same actual producer prefix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT ObsT lastOf)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (rootTag)
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry

/-- Keeping actual earlier producer entries preserves the captured initial token witnesses. -/
theorem dispatch_tags_mono {before : StateGI RootT source KemSK} {entries later : List Entry}
    (subset : ∀ entry ∈ entries, entry ∈ later) (prior : DispatchTags before entries) :
    DispatchTags before later := by
  intro held selected root token
  obtain ⟨entry, member, handle, tag⟩ := prior held selected root token
  exact ⟨entry, subset entry member, handle, tag⟩

/-- An absent captured challenge has no token witness to discharge. -/
theorem dispatch_tags_none (before : StateGI RootT source KemSK) (entries : List Entry)
    (absent : before.selected = none) : DispatchTags before entries := by
  intro held selected
  rw [absent] at selected
  cases selected


open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
private theorem initial_build_source
    (refused : Option Nat) (bit : Bool) (session : Nat) (left right : Slice U8)
    (client : StateGI RootT source KemSK)
    (admitted : !client.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right) :
    (initialG lastOf refused bit (.inl (.inr (.build session left right)))).run client =
      (do
        let viewed ← (VSpec RootT ObsT source KemSK).query .view
        let completed ← (VSpec RootT ObsT source KemSK).query (.low viewed.parsed (.inl (.inr (.build session (some (if bit then right else left))))))
        pure (completed.1, ({ client with
          core := afterLowG lastOf none (.inl (.inr (.build session (some (if bit then right else left)))))
            completed.1 completed.2 viewed client.core
          selected := some ⟨session, left, right, viewed, client.core.roots,
            client.transcript, client.core.history.position, client.sourceOrdinal⟩
          sourceOrdinal := client.sourceOrdinal + 1
          transcript := client.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right completed.1] }))) := by
  simp only [initialG, StateT.run, admitted, and_self, ite_true, lowViewG, bind_assoc, pure_bind]

/-- An admitted initial Build uses exactly its real view callback followed by its one Build callback. -/
theorem initial_build_run {WordState : Type}
    (word : QueryImpl (VSpec RootT ObsT source KemSK) (StateT WordState ProbComp))
    (refused : Option Nat) (bit : Bool) (session : Nat) (left right : Slice U8)
    (client : StateGI RootT source KemSK) (before : WordState)
    (admitted : !client.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right) :
    (stack (initialG lastOf refused bit) word (.inl (.inr (.build session left right)))).run (client, before) =
      (do
        let viewed ← (word .view).run before
        let completed ← (word (.low viewed.1.parsed (.inl (.inr (.build session (some (if bit then right else left))))))).run viewed.2
        pure (completed.1.1, ({ client with
          core := afterLowG lastOf none (.inl (.inr (.build session (some (if bit then right else left)))))
            completed.1.1 completed.1.2 viewed.1 client.core
          selected := some ⟨session, left, right, viewed.1, client.core.roots,
            client.transcript, client.core.history.position, client.sourceOrdinal⟩
          sourceOrdinal := client.sourceOrdinal + 1
          transcript := client.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right completed.1.1] }, completed.2))) := by
  rw [stack_apply, initial_build_source refused bit session left right client admitted]
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    simulateQ_pure, id_map, StateT.run_bind, StateT.run_pure, map_bind, map_pure]

/-- A supported admitted Build retains the SAME complete view and Build callback cuts. -/
theorem initial_build_supported {WordState : Type}
    (word : QueryImpl (VSpec RootT ObsT source KemSK) (StateT WordState ProbComp))
    (refused : Option Nat) (bit : Bool) (session : Nat) (left right : Slice U8)
    (client : StateGI RootT source KemSK) (before : WordState)
    (admitted : !client.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
    (result : Option PqxdhServerRegistrationPublication.Response × (StateGI RootT source KemSK × WordState))
    (called : result ∈ support ((stack (initialG lastOf refused bit) word (.inl (.inr (.build session left right)))).run (client, before))) :
    ∃ viewed : View RootT × WordState, viewed ∈ support ((word .view).run before) ∧
      ∃ completed : (Option PqxdhServerRegistrationPublication.Response × ObsT) × WordState,
        completed ∈ support ((word (.low viewed.1.parsed (.inl (.inr (.build session (some (if bit then right else left))))))).run viewed.2) ∧
        result = (completed.1.1, ({ client with
          core := afterLowG lastOf none (.inl (.inr (.build session (some (if bit then right else left)))))
            completed.1.1 completed.1.2 viewed.1 client.core
          selected := some ⟨session, left, right, viewed.1, client.core.roots,
            client.transcript, client.core.history.position, client.sourceOrdinal⟩
          sourceOrdinal := client.sourceOrdinal + 1
          transcript := client.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right completed.1.1] }, completed.2)) := by
  rw [initial_build_run word refused bit session left right client before admitted] at called
  obtain ⟨viewed, viewSupport, rest⟩ := mem_support_bind_peel _ _ called
  obtain ⟨completed, buildSupport, terminal⟩ := mem_support_bind_peel _ _ rest
  exact ⟨viewed, viewSupport, completed, buildSupport, by simpa only [mem_support_pure_iff] using terminal⟩

private theorem initial_build_tags {WordState : Type}
    (word : QueryImpl (VSpec RootT ObsT source KemSK) (StateT WordState ProbComp))
    (entriesOf : WordState → List Entry) (Inv : WordState → Prop)
    (step : ∀ query before result, Inv before →
      result ∈ support ((word query).run before) → Inv result.2 ∧ entriesOf before <+: entriesOf result.2)
    (tokens : ∀ before viewed, Inv before → viewed ∈ support ((word .view).run before) →
      ∀ session root, viewed.1.tokens session = some root →
        ∃ entry ∈ entriesOf viewed.2, entry.binding.handle = session ∧ root.2 = rootTag entry.binding.root)
    (refused : Option Nat) (bit : Bool) (session : Nat) (left right : Slice U8)
    (client : StateGI RootT source KemSK) (before : WordState)
    (admitted : !client.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
    (prior : Inv before)
    (result : Option PqxdhServerRegistrationPublication.Response × (StateGI RootT source KemSK × WordState))
    (called : result ∈ support ((stack (initialG lastOf refused bit) word
      (.inl (.inr (.build session left right)))).run (client, before))) :
    Inv result.2.2 ∧ DispatchTags result.2.1 (entriesOf result.2.2) := by
  obtain ⟨viewed, viewSupport, completed, buildSupport, resultEq⟩ :=
    initial_build_supported word refused bit session left right client before admitted result called
  clear called
  rw [resultEq]
  have viewInv := (step .view before viewed prior viewSupport).1
  have buildInv := step (.low viewed.1.parsed (.inl (.inr (.build session (some (if bit then right else left))))))
    viewed.2 completed viewInv buildSupport
  refine ⟨buildInv.1, ?_⟩
  intro held selected root found
  cases selected
  obtain ⟨entry, member, handle, tag⟩ := tokens before viewed prior viewSupport session root found
  obtain ⟨tail, sameEntries⟩ := buildInv.2
  refine ⟨entry, ?_, handle, tag⟩
  rw [← sameEntries]
  exact List.mem_append_left _ member

section Word
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (ProductWordInv productWord product_word_step product_view_tokens)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open PqxdhCorrelatedExtractFamily (Message)
variable {n : Nat} {I P E R Error : Type} {base : OracleSpec I}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (budget : PqxdhDeploymentInterface.Budget)
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared
local notation "LibState" => (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
  RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List Entry
local notation "Tagged" => LibState × (Nat → Option Message)
local notation "ViewSpec" => VSpec RootT ObsT source KemSK
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)

/-- Every actual Word program preserves its joint producer invariant and all earlier entries. -/
theorem product_programI (ready : Ready) (target : Session) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) {α : Type} (work : OracleComp ViewSpec α) (entries : List Entry)
    (before : Tagged) (result : α × Tagged) :
    ProductWordInv (setup := setup) before ∧ entries <+: before.1.2 →
    result ∈ support ((simulateQ (productWord configuration budget ready target prepared candidate) work).run before) →
    ProductWordInv (setup := setup) result.2 ∧ entries <+: result.2.1.2 :=
  fun prior called => OracleComp.simulateQ_run_preserves_inv_of_query
    (productWord configuration budget ready target prepared candidate)
    (fun state => ProductWordInv (setup := setup) state ∧ entries <+: state.1.2)
    (fun query state invariant point supported => product_word_step configuration budget ready target prepared candidate
      entries query state point invariant supported) work before prior result called


/-- The admitted initial Build captures producer-backed token tags from its SAME actual view. -/
theorem initial_product_build (ready : Ready) (target : Session) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) (refused : Option Nat) (bit : Bool)
    (session : Nat) (left right : Slice U8) (client : StateGI RootT source KemSK) (before : Tagged)
    (admitted : !client.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
    (prior : ProductWordInv (setup := setup) before)
    (result : (Combined).Range (.inl (.inr (.build session left right))) × (StateGI RootT source KemSK × Tagged))
    (called : result ∈ support ((stack (initialG lastOf refused bit)
      (productWord configuration budget ready target prepared candidate) (.inl (.inr (.build session left right)))).run (client, before))) :
    ProductWordInv (setup := setup) result.2.2 ∧ DispatchTags result.2.1 result.2.2.1.2 := by
  exact initial_build_tags (productWord configuration budget ready target prepared candidate)
    (fun state => state.1.2) (ProductWordInv (setup := setup))
    (fun query state point invariant supported => product_word_step configuration budget ready target prepared candidate
      state.1.2 query state point ⟨invariant, List.prefix_refl _⟩ supported)
    (product_view_tokens configuration budget ready target prepared candidate)
    refused bit session left right client before admitted prior result called
#guard_full_output_values initial_build_run includes [initial_build_source, stack_apply]
#guard_full_output_values initial_build_supported includes [initial_build_run, mem_support_bind_peel]
#guard_full_output_values initial_product_build includes [initial_build_tags, product_word_step, product_view_tokens]
end Word
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.dispatch_tags_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.dispatch_tags_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.dispatch_tags_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.dispatch_tags_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_build_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_build_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_build_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_build_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.product_programI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.product_programI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_product_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_product_build
