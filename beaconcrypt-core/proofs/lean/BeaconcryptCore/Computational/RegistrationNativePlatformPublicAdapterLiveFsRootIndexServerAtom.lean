-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomProduct
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomProductLib
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomTags
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomRoster

/-! The tested Server root has a logged family coordinate in the actual tagged game. The product execution combines each tag with the producer record and transcript evidence for the same run. -/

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
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG projC proj1 decisionG)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT headTag headKind taggedStack initialT taggedKind)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (logged uniformRun)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)

local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

section Prepare
variable {I KemSK : Type} {base : OracleSpec I} {setup : PqxdhServerAuthExperiment.Setup base KemSK}

/-- The prepared family places the selected key at the selected index. -/
theorem prepare_selected (count : Nat) (selected : Fin (count + 1)) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (hprepared : prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected)) :
    selected.val < prepared.pairs.length ∧ (prepared.pairs[selected.val]?).map Prod.fst = some prepared.publicKey := by
  unfold RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare at hprepared
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hprepared
  obtain ⟨chosen, -, others, -, pair, -, rfl⟩ := hprepared
  refine ⟨by simp only [List.length_ofFn]; exact selected.isLt, ?_⟩
  simp only [List.getElem?_ofFn, selected.isLt, ↓reduceDIte, Fin.eta, Fin.insertNth_apply_same, Option.map_some]

end Prepare

section Source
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
variable (budget : PqxdhDeploymentInterface.Budget)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)

local notation "startup" => RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- `RosterPairs` gives `KeyAlign`. -/
theorem keyAlign_of (roster : RosterPairs (n := n) configuration identityIndex identifier rng bounds adversary budget previous) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.KeyAlign (n := n) configuration identityIndex identifier rng bounds
      adversary budget previous := by
  intro packet ready returned σ prepared hprepared candidate roots r hr snapshot present key found
  obtain ⟨bound, selectedKey⟩ := prepare_selected (setup := setup) budget.create σ.2 prepared hprepared
  have same := roster packet ready returned σ prepared candidate roots r hr snapshot present σ.2.val key bound found
  rw [selectedKey] at same
  exact (Option.some.inj same).symm

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The three product obligations give `Coupling`. -/
theorem coupling_of (tagged : ProductTagged (n := n) configuration identityIndex identifier rng bounds adversary budget previous)
    (lib : ProductLib (n := n) configuration identityIndex identifier rng bounds adversary budget previous)
    (tags : ProductTags (n := n) configuration identityIndex identifier rng bounds adversary budget previous) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.Coupling (n := n) configuration identityIndex identifier rng bounds
      adversary budget previous := by
  intro packet ready returned σ prepared hprepared y hy
  obtain ⟨candidate, roots, p, hp, value, client⟩ := tagged packet ready returned σ prepared hprepared y hy
  obtain ⟨r, hr, rvalue, rclient, rlib⟩ := lib packet ready returned σ prepared candidate roots p hp
  refine ⟨candidate, roots, r, hr, rvalue.trans value, rclient.trans (by rw [client]), ?_⟩
  rw [← client, rlib]
  exact tags packet ready returned σ prepared candidate roots p hp

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Assembly: the four source obligations give the Server case of `TagCover`. -/
theorem assembly (coupling : Coupling (n := n) configuration identityIndex identifier rng bounds adversary budget previous)
    (lib : LibLive (n := n) configuration identityIndex identifier rng bounds adversary budget previous)
    (keyAlign : KeyAlign (n := n) configuration identityIndex identifier rng bounds adversary budget previous) :
    ServerCover (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous := by
  intro packet hpacket ready hready σ w z hz won server
  obtain ⟨prepared, hprepared, y, hy, hzy⟩ := kind_point (n := n) configuration bounds adversary budget filter guess previous ready σ w z hz
  obtain ⟨candidate, roots, r, hr, hvalue, hclient, tags⟩ := coupling packet ready hready σ prepared hprepared y hy
  obtain ⟨good, records⟩ := lib packet ready hready σ prepared candidate roots r hr
  rw [hzy] at won server
  have wonR : RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision setup.source budget filter guess σ w
      (r.1.1, r.1.2.ledger) r.1.2 = true := by
    rw [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.decision_source setup.source budget filter guess σ w r.1 r.1.2, hclient, hvalue]
    exact won
  obtain ⟨-, witness, found, target, -⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_decision_witness setup.source budget filter guess σ w
      (r.1.1, r.1.2.ledger) r.1.2 wonR
  obtain ⟨snapshot, origin, current, linked, head, -, originEq, linkEq, accept, creation, -⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_witness_spec setup.source budget
      (r.1.1, r.1.2.ledger) r.1.2.snapshots r.1.2.history witness found
  obtain ⟨sessionEq, ordinalEq, key, keyEq, keyAt⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_link_session setup.source.crypto
      r.1.2.ledger.ledger.transcript snapshot linked linkEq
  have kindEq : headKind y.1.2.1 = some .server := server
  obtain ⟨S, hS, kS⟩ : ∃ S, y.1.2.1.snapshots.head? = some S ∧ S.origin.map (·.kind) = some .server := by
    unfold headKind at kindEq
    cases hs : y.1.2.1.snapshots.head? with
    | none => simp [hs] at kindEq
    | some S => exact ⟨S, rfl, by simpa [hs] using kindEq⟩
  obtain ⟨infoY, hinfo, hkind⟩ : ∃ infoY, S.origin = some infoY ∧ infoY.kind = .server := by
    cases ho : S.origin with
    | none => simp [ho] at kS
    | some i => exact ⟨i, rfl, by simpa [ho] using kS⟩
  have snaps := congrArg StateG.snapshots hclient
  have heads : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.sourceSnapshot snapshot =
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.mapSnapshot Prod.fst S := by
    have same := congrArg List.head? snaps
    simp only [proj1, projC, List.head?_map, head, hS, Option.map_some] at same
    exact Option.some.inj same
  have scopeEq : snapshot.scope = S.scope :=
    congrArg RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot.scope heads
  have originMap := congrArg RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot.origin heads
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.sourceSnapshot,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.mapSnapshot, originEq, hinfo, Option.map_some] at originMap
  have sessEq : origin.session = infoY.session :=
    congrArg RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Info.session (Option.some.inj originMap)
  obtain ⟨⟨keyId, peer⟩, sessions⟩ := tags S (List.mem_of_mem_head? hS) infoY hinfo hkind
  rw [scopeEq, peer] at sessionEq
  simp only [originEq, Option.bind_some] at sessionEq
  have hsess : infoY.session = some linked.session := sessEq ▸ sessionEq
  obtain ⟨entry, member, handleEq, tagEq⟩ := sessions linked.session hsess
  obtain ⟨admitted, raw, acceptRaw, candidateRaw, ordinalRaw, keysRaw⟩ := records entry member
  have ord : entry.ordinal = σ.1.val := by
    have wires : RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal canonical r.1.2.ledger.ledger.transcript linked.session =
        RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal RegistrationNativeConcreteCodec.wire
          r.1.2.ledger.ledger.transcript linked.session := ordinal_canonical _ _ _
    rw [wires, ← handleEq, ordinalRaw] at ordinalEq
    rw [Option.some.inj ordinalEq, ← accept, target]
  have keyIs : key = RegistrationRootInput.pqKey entry.binding.context.authenticated.registration.beacon_pq_public_key := by
    rw [← handleEq] at keyEq
    simp [RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey, acceptRaw, candidateRaw, keysRaw,
      RegistrationRootInput.keys] at keyEq
    exact keyEq.symm
  have creationEq : linked.creation = σ.2.val := by rw [← creation, target]
  have pk := keyAlign packet ready hready σ prepared hprepared candidate roots r hr snapshot (List.mem_of_mem_head? head) key
    (creationEq ▸ keyAt)
  have atom := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedAtom.selected_atom configuration
    ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val
    entry (good entry member) ord (by rw [← keyIs, pk])
  have tagSome : infoY.root.2 = some (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message entry.binding.root.original) := by
    rw [tagEq]
    simp [rootTag, atom, admitted]
  have headSome : headTag y.1.2.1 =
      some (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message entry.binding.root.original) := by
    unfold headTag
    rw [hS]
    simp [hinfo, tagSome]
  have zTag : z.1.1.2 = some (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message entry.binding.root.original) := by
    rw [hzy]
    exact headSome
  exact ⟨_, zTag, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.kind_tags_logged (n := n) configuration bounds
    adversary budget filter guess previous ready σ w z hz _ zTag⟩

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- An eligible tested Server root carries the coordinate of a logged family query. -/
theorem server_cover : ServerCover (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous := by
  have coupled := coupling_of (n := n) configuration identityIndex identifier rng bounds adversary budget previous
    (product_tagged (n := n) configuration identityIndex identifier rng bounds adversary budget previous)
    (product_lib (n := n) configuration identityIndex identifier rng bounds adversary budget previous)
    (product_tags (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget previous)
  have aligned := keyAlign_of (n := n) configuration identityIndex identifier rng bounds adversary budget previous
    (roster_pairs (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget previous)
  exact assembly (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
    coupled (lib_live (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget previous) aligned

#guard_full_output_values server_cover includes [lib_live, coupling_of, keyAlign_of, kind_point]

end Source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.prepare_selected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.prepare_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.keyAlign_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.keyAlign_of

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.coupling_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.coupling_of

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.assembly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.assembly

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.server_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.server_cover
