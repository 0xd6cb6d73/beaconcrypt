-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomTagsWord

/-! Every Server snapshot in the monitored tagged execution carries the root tag of its actual Accept producer. -/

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

open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (recordOwner)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Info Roots build)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (Snapshot note)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope isSend)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (initialT read_keeps)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack_run)

local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec

private def ownerKind : RecordOwner → RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind
  | .serverPeer _ => .server
  | .beacon _ => .beacon

private def RootTags (entries : List Entry) (roots : Roots RootT) : Prop :=
  ∀ owner info, roots owner = some info →
    info.kind = ownerKind owner ∧
    (info.kind = .server → ∀ handle, info.session = some handle →
      ∃ entry ∈ entries, entry.binding.handle = handle ∧ info.root.2 = rootTag entry.binding.root)

private def TokenTags (entries : List Entry) (tokens : Nat → Option RootT) : Prop :=
  ∀ handle root, tokens handle = some root →
    ∃ entry ∈ entries, entry.binding.handle = handle ∧ root.2 = rootTag entry.binding.root

private theorem update_roots (entries : List Entry) (roots : Roots RootT) (query : (Low).Domain)
    (reply : (Low).Range query) (last : Option RootT) (tokens : Nat → Option RootT)
    (prior : RootTags entries roots) (known : TokenTags entries tokens) :
    RootTags entries (updateG query reply last tokens roots) := by
  classical
  rcases query with (coin | command) | refused
  · exact prior
  · cases command with
    | build handle payload =>
      cases reply with
      | none => exact prior
      | some response =>
        intro owner info found
        by_cases same : owner = .serverPeer response.keyId
        · subst owner
          simp only [updateG, build, Function.update_self, Option.map_eq_some_iff] at found
          obtain ⟨root, token, rfl⟩ := found
          refine ⟨rfl, ?_⟩
          intro _ recorded sameHandle
          cases sameHandle
          exact known handle root token
        · have old : roots owner = some info := by
            simpa only [updateG, build, Function.update_of_ne same] using found
          exact prior owner info old
    | finish index raw =>
      cases reply with
      | none => exact prior
      | some response =>
        intro owner info found
        by_cases same : owner = .beacon index
        · subst owner
          simp only [updateG, finishG, Function.update_self, Option.map_eq_some_iff] at found
          obtain ⟨root, _, rfl⟩ := found
          exact ⟨rfl, fun impossible => by cases impossible⟩
        · have old : roots owner = some info := by
            simpa only [updateG, finishG, Function.update_of_ne same] using found
          exact prior owner info old
    | _ => exact prior
  · exact prior

variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

private theorem note_snapshots (entries : List Entry) (before : StateG RootT source KemSK)
    (scope : Option Scope) (query : (Low).Domain) (reply : (Low).Range query) (obs : ObsT) (view : View RootT)
    (prior : RootTags entries before.roots) (saved : ServerTags before entries) :
    ServerTags (afterLowG lastOf scope query reply obs view before) entries := by
  intro snapshot member info origin server
  cases scope with
  | none =>
    exact saved snapshot member info origin server
  | some selected =>
    by_cases send : isSend query
    · simp only [afterLowG, note, send, ↓reduceIte, List.mem_append, List.mem_singleton] at member
      rcases member with old | rfl
      · exact saved snapshot old info origin server
      · have old := prior (recordOwner selected.handle) info origin
        cases h : selected.handle with
        | peer key =>
          exact ⟨⟨key, rfl⟩, old.2 server⟩
        | owner index =>
          have kind : info.kind = .beacon := by simpa only [h, recordOwner, ownerKind] using old.1
          cases kind.symm.trans server
    · exact saved snapshot (by simpa only [afterLowG, note, send, Bool.false_eq_true, ↓reduceIte] using member) info origin server

private theorem roots_grow (earlier later : List Entry) (roots : Roots RootT) (prefixProof : earlier <+: later)
    (prior : RootTags earlier roots) : RootTags later roots := by
  intro owner info found
  refine ⟨(prior owner info found).1, ?_⟩
  intro server handle session
  obtain ⟨entry, member, same, tag⟩ := (prior owner info found).2 server handle session
  exact ⟨entry, prefixProof.subset member, same, tag⟩

private theorem snapshots_grow (earlier later : List Entry) (client : StateG RootT source KemSK)
    (prefixProof : earlier <+: later) (prior : ServerTags client earlier) : ServerTags client later := by
  intro snapshot member info origin server
  obtain ⟨peer, linked⟩ := prior snapshot member info origin server
  refine ⟨peer, ?_⟩
  intro handle session
  obtain ⟨entry, recorded, same, tag⟩ := linked handle session
  exact ⟨entry, prefixProof.subset recorded, same, tag⟩

section Product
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
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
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
local notation "LibState" => (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
  RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List Entry

local notation "Tagged" => LibState × (Nat → Option Message)
local notation "ProductState" => StateG RootT source KemSK × Tagged
local notation "RecordSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) PqxdhDeploymentInterface.Mode.P
local notation "codec" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
  originalGenerators originalCrypto originalLocal originalContainers [AdapterServerConstructorPrimitive.Standard] in
private def ProductInv (z : ProductState) : Prop :=
  ProductWordInv (setup := setup) z.2 ∧ RootTags z.2.1.2 z.1.roots ∧ ServerTags z.1 z.2.1.2

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations]
  [AdapterServerConstructorPrimitive.Standard] in
private theorem low_inv (ready : Ready) (σ : Session) (prepared : Prepared KemSK) (candidate : MlKemSharedSecret)
    (scope : Option Scope) (query : (Low).Domain) (z : ProductState) (prior : ProductInv (setup := setup) z) :
    ∀ y ∈ support ((stack (lowG lastOf scope)
      (productWord (n := n) configuration budget ready σ prepared candidate) query).run z),
      ProductInv (setup := setup) y.2 := by
  intro y supported
  obtain ⟨client, current⟩ := z
  rw [stack_apply, support_map] at supported
  obtain ⟨point, reached, rfl⟩ := supported
  have unfolded : (lowG (source := source) (KemSK := KemSK) lastOf scope query).run client = (do
      let view ← (VSpec RootT ObsT source KemSK).query .view
      let result ← (VSpec RootT ObsT source KemSK).query (.low view.parsed query)
      pure (result.1, afterLowG lastOf scope query result.1 result.2 view client)) := rfl
  rw [unfolded] at reached
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨opening, viewed, low, called, rfl⟩ := reached
  have first := product_word_step configuration budget ready σ prepared candidate current.1.2 .view current opening
    ⟨prior.1, List.prefix_refl _⟩ viewed
  have second := product_word_step configuration budget ready σ prepared candidate opening.2.1.2
    (.low opening.1.parsed query) opening.2 low ⟨first.1, List.prefix_refl _⟩ called
  have tokens : TokenTags opening.2.1.2 opening.1.tokens :=
    product_view_tokens configuration budget ready σ prepared candidate current opening prior.1 viewed
  have keptRoots := update_roots opening.2.1.2 client.roots query low.1.1 (lastOf low.1.2) opening.1.tokens
    (roots_grow current.1.2 opening.2.1.2 client.roots first.2 prior.2.1) tokens
  have keptSnapshots := note_snapshots current.1.2 client scope query low.1.1 low.1.2 opening.1 prior.2.1 prior.2.2
  exact ⟨second.1,
    roots_grow opening.2.1.2 low.2.1.2 _ second.2 keptRoots,
    snapshots_grow current.1.2 low.2.1.2 _ (first.2.trans second.2) keptSnapshots⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations]
  [AdapterServerConstructorPrimitive.Standard] in
private theorem query_inv (ready : Ready) (σ : Session) (prepared : Prepared KemSK) (candidate : MlKemSharedSecret)
    (request : (RecordSpec).Domain) (z : ProductState) (prior : ProductInv (setup := setup) z) :
    ∀ y ∈ support ((stack (ledgerG lastOf setup.source.crypto ready.initial.public.serverKeyId bounds (some σ.2.val))
      (productWord (n := n) configuration budget ready σ prepared candidate) request).run z),
      ProductInv (setup := setup) y.2 := by
  intro y supported
  let word := productWord (n := n) configuration budget ready σ prepared candidate
  obtain ⟨client, current⟩ := z
  rw [stack_apply, support_map] at supported
  obtain ⟨point, reached, rfl⟩ := supported
  cases request with
  | inl request =>
    have unfolded : (ledgerG (source := source) (KemSK := KemSK) lastOf setup.source.crypto
        ready.initial.public.serverKeyId bounds (some σ.2.val) (.inl request)).run client =
      (simulateQ (lowG lastOf (scopeG request client))
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler setup.source.crypto codec
          ready.initial.public.serverKeyId bounds .P) request).run client.ledger)).run client >>=
        fun result => pure (result.1.1, { result.2 with ledger := result.1.2 }) := rfl
    rw [unfolded, simulateQ_bind, StateT.run_bind, stack_run] at reached
    simp only [simulateQ_pure, StateT.run_pure, bind_map_left, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at reached
    obtain ⟨middle, consumed, rfl⟩ := reached
    have kept := OracleComp.simulateQ_run_preserves_inv_of_query (stack (lowG lastOf (scopeG request client)) word)
      (ProductInv (setup := setup)) (low_inv configuration budget ready σ prepared candidate (scopeG request client))
      _ (client, current) prior middle consumed
    exact ⟨kept.1, kept.2.1, kept.2.2⟩
  | inr request =>
    have observed : point.1 ∈ support ((readG (ObsT := ObsT) (some σ.2.val) request).run client) := by
      apply OracleComp.support_simulateQ_run'_subset word _ current
      rw [StateT.run'_eq, support_map]
      exact ⟨point, reached, rfl⟩
    obtain ⟨roots, snapshots⟩ := read_keeps (some σ.2.val) request client point.1 observed
    have kept := OracleComp.simulateQ_run_preserves_inv_of_query word
      (fun state => ProductWordInv (setup := setup) state ∧ current.1.2 <+: state.1.2)
      (fun query state invariant result called => product_word_step configuration budget ready σ prepared candidate
        current.1.2 query state result invariant called)
      _ current ⟨prior.1, List.prefix_refl _⟩ point reached
    refine ⟨kept.1, ?_, ?_⟩
    · change RootTags point.2.1.2 point.1.2.roots
      rw [roots]
      exact roots_grow current.1.2 point.2.1.2 _ kept.2 prior.2.1
    · intro snapshot member
      change snapshot ∈ point.1.2.snapshots at member
      rw [snapshots] at member
      exact snapshots_grow current.1.2 point.2.1.2 client kept.2 prior.2.2 snapshot member

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual product run preserves the Server tag and peer scope of every captured origin. -/
theorem product_tags : ProductTags (n := n) configuration identityIndex identifier rng bounds adversary budget previous := by
  intro packet ready returned σ prepared candidate roots point supported
  let word := productWord (n := n) configuration budget ready σ prepared candidate
  let cold : LibState :=
    (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((RegistrationNativeSecretWordKemPool.empty, none), [])),
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [])), ⟨none, none, []⟩), [])
  have aligned := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelStartupHistory.startup_aligned
    setup configuration.generator configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration
    previous identityIndex identifier rng packet ready returned (RegistrationNativeSecretWordKemPool.empty, none) ∅ roots
  have initial : ProductInv (setup := setup) (initialT (source := source) (KemSK := KemSK), cold, fun _ => none) := by
    refine ⟨⟨⟨aligned, ?_, rfl⟩, ?_⟩, ?_, ?_⟩
    · simp [cold, RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Covered]
    · intro handle
      rfl
    · intro owner info found
      simp [initialT] at found
    · intro snapshot member
      simp [initialT] at member
  have reached := OracleComp.simulateQ_run_preserves_inv_of_query
    (stack (ledgerG lastOf setup.source.crypto ready.initial.public.serverKeyId bounds (some σ.2.val)) word)
    (ProductInv (setup := setup)) (query_inv configuration bounds budget ready σ prepared candidate)
    (adversary ready.initial.public) (initialT, cold, fun _ => none) initial point supported
  exact reached.2.2

#guard_full_output_values product_tags includes [product_word_step, product_view_tokens,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelStartupHistory.startup_aligned]

end Product
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.product_tags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.product_tags
