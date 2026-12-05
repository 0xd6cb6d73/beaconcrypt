-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomGenericCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomLink
/-! Server case of the tested-root coverage law `TagCover`, part 2 (product world): one run of the live adversary that carries both the provenance tags and the producer records, and the source obligations of the coupling of the tagged world with the producer-monitor world.

`productRun` runs the tagged client stack (`ledgerG lastOf` over the generic tagged Word service `wordTG` of `LiveFsRootIndexServerAtomGenericCore`) on the producer monitor `LiveFsCellKernelTypedProducerSelected.service` at the KEM coordinates of the F19 root client (selected creation `σ.2.val`, selected Accept `σ.1.val`, the prepared pairs, key and challenge), from the tagged initial client state, the cold producer-monitor state and the empty token table. Its Word trace is the trace of the RootModel state inside the producer-monitor state.

The obligations are definitions only; no statement here assumes them. `ProductTagged`: every supported run of the tagged uniform client `taggedUniform` is the projection of a supported product run. `ProductLib`: every supported product run projects to a supported run of the literal producer-monitor client `libClient`. `ProductTags`: along every supported product run the Server-kind snapshot origins carry the coordinates of producer records (`ServerTags`). `GhostInv` and `GhostStep` are the per-query form of the last one on the token table: each token tag is the coordinate of the last producer record with that handle, and every wrapper callback over the producer monitor keeps this. With `RosterPairs` (F-WP24a4k), these give the Server case `ServerCover` through the reductions of the final F-WP24a4 assembly. -/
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

/-! ### The product world over the producer monitor -/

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

/-- The product world: the tagged client over the generic tagged Word service on the producer monitor. -/
noncomputable def productRun (ready : Ready) (σ : Session) (prepared : Prepared KemSK) (candidate : MlKemSharedSecret)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) :=
  (simulateQ (stack (ledgerG lastOf setup.source.crypto ready.initial.public.serverKeyId bounds (some σ.2.val))
      (wordTG (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
          configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val)
        (fun x : LibState => x.1.1.1.2.2) ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)))
    (adversary ready.initial.public)).run
    (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.initialT,
      ((((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((RegistrationNativeSecretWordKemPool.empty, none), [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [])), ⟨none, none, []⟩), []), fun _ => none))

/-- Every tagged uniform run is the projection of a product run (forget memo, receipts and producer records). -/
def ProductTagged : Prop :=
  ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ σ : Session, ∀ prepared : Prepared KemSK,
    prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create σ.2) →
    ∀ y ∈ support (RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.taggedUniform configuration bounds adversary budget previous ready σ prepared),
      ∃ candidate roots, ∃ p ∈ support (productRun configuration bounds adversary budget previous ready σ prepared candidate roots),
        p.1 = y.1.1 ∧ p.2.1 = y.1.2.1

/-- Every product run projects to a producer-monitor run of the literal client (forget tags; literal client state). -/
def ProductLib : Prop :=
  ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ σ : Session, ∀ prepared : Prepared KemSK, ∀ candidate roots,
    ∀ p ∈ support (productRun configuration bounds adversary budget previous ready σ prepared candidate roots),
      ∃ r ∈ support (RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.libClient configuration bounds adversary budget previous
          ready σ prepared candidate roots),
        r.1.1 = p.1 ∧ proj1 r.1.2 = projC Prod.fst p.2.1 ∧ r.2 = p.2.2.1

/-- The tag invariant of the product world. -/
def ProductTags : Prop :=
  ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ σ : Session, ∀ prepared : Prepared KemSK, ∀ candidate roots,
    ∀ p ∈ support (productRun configuration bounds adversary budget previous ready σ prepared candidate roots),
      RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ServerTags p.2.1 p.2.2.1.2

/-- Ghost part of the tag invariant: each token tag is the coordinate of the last producer record with that handle. -/
def GhostInv (x : LibState) (tags : Nat → Option Message) : Prop :=
  ∀ handle, tags handle = ((x.2.filter fun entry => entry.binding.handle = handle).getLast?).bind
    fun entry => RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.rootTag entry.binding.root

/-- Per Word query: every callback of the generic wrapper over the producer monitor preserves `GhostInv`; its Accept case is the per-Accept lemma that the last fixed WordRead appended by a successful Accept callback is the root of the Binding that callback retains. -/
def GhostStep : Prop :=
  ∀ (ready : Ready) (σ : Session) (prepared : Prepared KemSK) (candidate : MlKemSharedSecret)
    (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain) (before : LibState) (tags : Nat → Option Message) (result),
    result ∈ support ((wrapperP (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
        configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val)
      (fun x : LibState => x.1.1.1.2.2) query).run (before, tags)) →
    GhostInv before tags → GhostInv result.2.1 result.2.2

end Product

#guard_full_output_values productRun includes [wordTG, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service,
  RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.productRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.productRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ProductTagged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ProductTagged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ProductLib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ProductLib

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ProductTags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ProductTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.GhostInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.GhostInv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.GhostStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.GhostStep
