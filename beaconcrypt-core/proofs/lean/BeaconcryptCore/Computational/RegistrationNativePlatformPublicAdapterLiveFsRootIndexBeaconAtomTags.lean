-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsProduct
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuildSelected

/-! The actual tested Beacon root carries its historical Finish coordinate. The proof joins the same-run captured owner handle and raw Finish to the selected Accept and successful Build challenge, using the early reserved KEM provider in either callback exposure mode. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom (ciphertextOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (libClient productRun)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (decisionG projC)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (headKind headTag taggedKind)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (logged uniformRun)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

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


open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG proj1)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (sourceSnapshot mapSnapshot)

/-- The same supported product run gives the tested Beacon origin a coordinate. -/
def BeaconProductCover : Prop :=
  ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ σ : Session,
    ∀ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create σ.2),
    ∀ candidate roots, ∀ p ∈ support (productRun configuration bounds adversary budget previous ready σ prepared candidate roots),
    ∀ w, decisionG setup.source budget filter guess σ w (p.1, p.2.1.ledger) (projC Prod.fst p.2.1) = true →
      headKind p.2.1 = some .beacon → (headTag p.2.1).isSome

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every actual winning Beacon product decision has a present head tag, without an external provenance premise. -/
theorem beacon_product_cover : BeaconProductCover (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous := by
  intro packet ready returned σ prepared hprepared candidate roots point supported winning won beacon
  have history := product_births configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget previous
    packet ready returned σ prepared candidate roots point supported
  obtain ⟨r, hr, valueEq, clientEq, _backendEq⟩ := product_lib (n := n) configuration identityIndex identifier rng bounds adversary budget previous
    packet ready returned σ prepared candidate roots point supported
  have wonR : RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision setup.source budget filter guess σ winning
      (r.1.1, r.1.2.ledger) r.1.2 = true := by
    rw [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.decision_source setup.source budget filter guess σ winning r.1 r.1.2, clientEq, valueEq]
    exact won
  obtain ⟨_quiet, witness, found, target, _fresh⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_decision_witness setup.source budget filter guess σ winning
      (r.1.1, r.1.2.ledger) r.1.2 wonR
  obtain ⟨snapshot, origin, current, linked, head, _kernel, originEq, linkEq, accept, creation, _rest⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_witness_spec setup.source budget
      (r.1.1, r.1.2.ledger) r.1.2.snapshots r.1.2.history witness found
  obtain ⟨_sessionEq, ordinalEq, key, keyEq, keyAt⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_link_session setup.source.crypto
      r.1.2.ledger.ledger.transcript snapshot linked linkEq
  obtain ⟨S, hS, kS⟩ : ∃ S, point.2.1.snapshots.head? = some S ∧ S.origin.map (·.kind) = some .beacon := by
    unfold headKind at beacon
    cases hs : point.2.1.snapshots.head? with
    | none => simp [hs] at beacon
    | some S => exact ⟨S, rfl, by simpa [hs] using beacon⟩
  obtain ⟨info, originTag, kindTag⟩ : ∃ info, S.origin = some info ∧ info.kind = .beacon := by
    cases ho : S.origin with
    | none => simp [ho] at kS
    | some info => exact ⟨info, rfl, by simpa [ho] using kS⟩
  have snaps := congrArg StateG.snapshots clientEq
  have heads : sourceSnapshot snapshot = mapSnapshot Prod.fst S := by
    have same := congrArg List.head? snaps
    simp only [proj1, projC, List.head?_map, head, hS, Option.map_some] at same
    exact Option.some.inj same
  have scopeEq : snapshot.scope = S.scope := congrArg RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot.scope heads
  have rosterEq := congrArg (fun s => s.publicRoster.handles) heads
  change (snapshot.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemHandle) = S.publicRoster.handles at rosterEq
  obtain ⟨index, handle, raw, scope, born, atHandle, _done, agreed⟩ := history.2.2.1 S (List.mem_of_mem_head? hS) info originTag kindTag
  have literalScope : snapshot.scope.handle = .owner index := by rw [scopeEq]; exact scope
  have retained := RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.client_link_owner setup.source.crypto
    r.1.2.ledger.ledger.transcript snapshot index linked literalScope linkEq
  rw [rosterEq, atHandle] at retained
  have creationEq : linked.creation = σ.2.val := by rw [← creation, target]
  have selectedHandle : handle = σ.2.val := (Option.some.inj retained).trans creationEq
  obtain ⟨published, response, ciphertext, finished, built, readFinish, readBuild⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.client_link_ciphertext setup.source.crypto
      r.1.2.ledger.ledger.transcript snapshot index linked literalScope linkEq
  have ledgers := congrArg StateG.ledger clientEq
  change r.1.2.ledger = point.2.1.ledger at ledgers
  have rawEq : published = TranscriptAuthParts.absSlice raw := agreed published (by rw [← ledgers]; exact finished)
  have roster := roster_pairs (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget previous
  have aligned := keyAlign_of (n := n) configuration identityIndex identifier rng bounds adversary budget previous roster
  have selectedKey := aligned packet ready returned σ prepared hprepared candidate roots r hr snapshot (List.mem_of_mem_head? head)
    key (creationEq ▸ keyAt)
  have ordinal : RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal canonical r.1.2.ledger.ledger.transcript linked.session = some σ.1.val := by
    rw [← accept, target] at ordinalEq
    exact ordinalEq
  have encapsulated : RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey setup.source.crypto
      (RegistrationNativeWire.ledgerCodec canonical) r.1.2.ledger.ledger.transcript linked.session = some prepared.publicKey := by
    rw [selectedKey] at keyEq
    exact keyEq
  have challenged := RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.build_challenge configuration objects ensureInit serverEd
    identityIndex identifier rng bounds adversary budget previous packet ready returned σ prepared hprepared candidate roots r hr
    linked.session response built ordinal encapsulated
  rw [readBuild] at challenged
  have challengeEq := Option.some.inj challenged
  rw [rawEq] at readFinish
  change (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)).bind
    (fun packet => some packet.public.kem_cipher_text) = some ciphertext at readFinish
  obtain ⟨decodedPacket, decoded, packetCipher⟩ := Option.bind_eq_some_iff.mp readFinish
  have nativeCipher : PqxdhPhase2InputBytes.ciphertext decodedPacket.public.kem_cipher_text = prepared.challenge := by
    rw [Option.some.inj packetCipher]
    exact challengeEq
  have tagged := live_birth_tag configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate
    index handle raw info.root.2 born selectedHandle decodedPacket decoded nativeCipher
  simpa only [headTag, hS, Option.bind_some, originTag] using tagged
end Source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.BeaconProductCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.BeaconProductCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.beacon_product_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.beacon_product_cover

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.beacon_product_cover includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.product_births,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomBuild.build_challenge,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.client_link_owner,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtom.client_link_ciphertext,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.live_birth_tag]
