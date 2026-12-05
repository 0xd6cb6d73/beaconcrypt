-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomGhost
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow

/-! The tagged Word queries preserve the producer roster and its ghost tags. A Build view identifies a producer for each live token. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open ratchet (RatchetChain)
open PqxdhKemIndCca
open PqxdhCorrelatedExtractFamily (Message)
open PqxdhCorrelatedExpand (RootSpec)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (lastFixed)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (coordinate)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (Report TagSpec report tokenUpdate)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT ObsT lastOf lastOf_compat tagView mapView_tag tauT
  wordT ledger_realize stack_realize stack_lower_base)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)

section Word
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable {Value : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)

local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "LibState" => (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
  RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List Entry

open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (forget)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected (service program_suffix)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore (query_invariant)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow (get_source)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow (getClient)
open RegistrationNativePlatformPublicAdapterLiveFsClientStopRule (clientStop)

local notation "Trace" => (fun state : LibState => Prod.snd (Prod.snd (Prod.fst (Prod.fst (Prod.fst state)))))
local notation "Tagged" => LibState × (Nat → Option Message)
local notation "Indexed" => Spec (n := n) (source := source) (KemSK := KemSK)
local notation "TaggedSpec" => TagSpec (n := n) (source := source) (KemSK := KemSK)
local notation "ViewSpec" => VSpec RootT ObsT source KemSK

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
/-- The producer roster and ghost table agree on the opening state. -/
def ProductWordInv (before : Tagged) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerCore.Invariant (setup := setup) before.1 ∧
    GhostInv before.1 before.2

private noncomputable def selectedWord (ready : Ready) (σ : Session) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) : QueryImpl Indexed (StateT LibState ProbComp) :=
  service configuration ready.initial.created ready.initial.credential
    σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val


private noncomputable def wrappedWord (ready : Ready) (σ : Session) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) : QueryImpl TaggedSpec (StateT Tagged ProbComp) :=
  wrapperP (selectedWord (n := n) configuration budget ready σ prepared candidate) Trace


/-- The exact tagged Word service used by the product run. -/
noncomputable def productWord (ready : Ready) (σ : Session) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) : QueryImpl ViewSpec (StateT Tagged ProbComp) :=
  wordTG (selectedWord configuration budget ready σ prepared candidate) Trace ready.initial.created ready.initial.credential
    (clientStop ready.initial.created ready.initial.credential σ)


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem wrapped_inv (ready : Ready) (σ : Session) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) (entries : List Entry) (query : (TaggedSpec).Domain) (before : Tagged)
    (result : (TaggedSpec).Range query × Tagged) :
    ProductWordInv (setup := setup) before ∧ entries <+: before.1.2 →
    result ∈ support (((wrappedWord (n := n) configuration budget ready σ prepared candidate) query).run before) →
    ProductWordInv (setup := setup) result.2 ∧ entries <+: result.2.1.2 := by
  intro prior called
  have ghost := ghost_step (n := n) configuration budget ready σ prepared candidate query before.1 before.2 result called prior.1.2
  change result ∈ support ((fun z => ((z.1, report (Trace before.1) (Trace z.2)),
    (z.2, tokenUpdate query z.1 (report (Trace before.1) (Trace z.2)) before.2))) <$>
      ((selectedWord (n := n) configuration budget ready σ prepared candidate) query).run before.1) at called
  obtain ⟨plain, reached, rfl⟩ := mem_support_map_peel _ _ called
  have kept := query_invariant configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs
    prepared.publicKey prepared.challenge candidate σ.1.val query before.1 plain prior.1.1 reached
  have queried : plain ∈ support ((simulateQ (selectedWord (n := n) configuration budget ready σ prepared candidate) ((Indexed).query query)).run before.1) := by
    rw [simulateQ_spec_query]
    exact reached
  have suffix := program_suffix configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs
    prepared.publicKey prepared.challenge candidate σ.1.val _ before.1 plain queried
  refine ⟨⟨kept, ghost⟩, prior.2.trans ?_⟩
  obtain ⟨later, eq⟩ := suffix
  exact ⟨later, eq.symm⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem tagged_program_inv (ready : Ready) (σ : Session) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) {α : Type} (work : OracleComp TaggedSpec α) (entries : List Entry)
    (before : Tagged) (result : α × Tagged) :
    ProductWordInv (setup := setup) before ∧ entries <+: before.1.2 →
    result ∈ support ((simulateQ (wrappedWord (n := n) configuration budget ready σ prepared candidate) work).run before) →
    ProductWordInv (setup := setup) result.2 ∧ entries <+: result.2.1.2 := by
  intro prior called
  exact OracleComp.simulateQ_run_preserves_inv_of_query (wrappedWord (n := n) configuration budget ready σ prepared candidate)
    (fun state => ProductWordInv (setup := setup) state ∧ entries <+: state.1.2)
    (fun query state invariant point supported => wrapped_inv configuration budget ready σ prepared candidate
      entries query state point invariant supported) work before prior result called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every tagged Word callback keeps earlier records in order and preserves the joint invariant. -/
theorem product_word_step (ready : Ready) (σ : Session) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) (entries : List Entry) (query : (ViewSpec).Domain) (before : Tagged)
    (result : (ViewSpec).Range query × Tagged) :
    ProductWordInv (setup := setup) before ∧ entries <+: before.1.2 →
    result ∈ support (((productWord (n := n) configuration budget ready σ prepared candidate) query).run before) →
    ProductWordInv (setup := setup) result.2 ∧ entries <+: result.2.1.2 := by
  intro prior called
  cases query with
  | view =>
    simp only [productWord, wordTG, StateT.run] at called
    obtain ⟨actual, reached, rfl⟩ := mem_support_map_peel _ _ called
    exact tagged_program_inv configuration budget ready σ prepared candidate _ entries before actual prior reached
  | low parsed low =>
    simp only [productWord, wordTG, StateT.run] at called
    obtain ⟨actual, reached, rfl⟩ := mem_support_map_peel _ _ called
    exact wrapped_inv configuration budget ready σ prepared candidate entries (.inl (.inl (parsed, low)))
      before actual prior reached
  | read transcript request =>
    exact tagged_program_inv configuration budget ready σ prepared candidate _ entries before result prior called
  | kem handle =>
    exact tagged_program_inv configuration budget ready σ prepared candidate _ entries before result prior called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem view_source (ready : Ready) (σ : Session) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) (before : Tagged) (result : View RootT × Tagged)
    (called : result ∈ support ((productWord configuration budget ready σ prepared candidate .view).run before)) :
    result.1 = tagView result.2.2 (sourceView result.2.1.1.1.1.1.1) := by
  have opened := get_source configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs
    prepared.publicKey prepared.challenge candidate σ.1.val before.1
  simp only [productWord, wordTG, lower, getClient, simulateQ_map, simulateQ_spec_query, forget] at called
  change result ∈ support ((fun point => (tagView point.2.2 point.1, point.2)) <$>
    ((sourceView <$> (Prod.fst <$> (wrappedWord configuration budget ready σ prepared candidate (.inl (.inr (.inl ())))))).run before)) at called
  rw [StateT.run_map, StateT.run_map] at called
  simp only [wrappedWord, wrapperP, selectedWord, StateT.run] at called
  simp only [StateT.run] at opened
  rw [opened] at called
  simp only [map_pure, mem_support_pure_iff] at called
  cases called
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every token shown in a Build opening view takes its tag from a matching actual producer record. -/
theorem product_view_tokens (ready : Ready) (σ : Session) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) (before : Tagged) (result : View RootT × Tagged)
    (prior : ProductWordInv (setup := setup) before)
    (called : result ∈ support ((productWord configuration budget ready σ prepared candidate .view).run before)) :
    ∀ handle root, result.1.tokens handle = some root →
      ∃ entry ∈ result.2.1.2, entry.binding.handle = handle ∧ root.2 = rootTag entry.binding.root := by
  intro handle root found
  have maintained := (product_word_step configuration budget ready σ prepared candidate before.1.2 .view before result
    ⟨prior, List.prefix_refl _⟩ called).1
  rw [view_source configuration budget ready σ prepared candidate before result called] at found
  simp only [tagView, sourceView, Option.map_eq_some_iff] at found
  obtain ⟨physical, token, rfl⟩ := found
  obtain ⟨_, _, store, render, covered, _, restored⟩ := maintained.1.1
  obtain ⟨someEntry, member, sameHandle, _⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerToken.token_entry
      result.2.1.1.1.1.1.1 result.2.1.1.1.2.1 store render
      result.2.1.1.2.retained result.2.1.2 maintained.1.2.2 covered restored handle physical token
  let matching := result.2.1.2.filter fun entry => entry.binding.handle = handle
  have inFilter : someEntry ∈ matching := List.mem_filter.mpr ⟨member, by simp [sameHandle]⟩
  have tag := maintained.2 handle
  change result.2.2 handle = matching.getLast?.bind (fun entry => rootTag entry.binding.root) at tag
  cases last : matching.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp last
    rw [empty] at inFilter
    cases inFilter
  | some entry =>
    obtain ⟨present, same⟩ := List.mem_filter.mp (List.mem_of_getLast? last)
    exact ⟨entry, present, of_decide_eq_true same, by simpa only [last, Option.bind_some] using tag⟩

#guard_full_output_values product_word_step includes [ghost_step, query_invariant, program_suffix]
#guard_full_output_values product_view_tokens includes [product_word_step, get_source, RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerToken.token_entry]

end Word
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ProductWordInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ProductWordInv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.productWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.productWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.product_word_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.product_word_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.product_view_tokens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.product_view_tokens
