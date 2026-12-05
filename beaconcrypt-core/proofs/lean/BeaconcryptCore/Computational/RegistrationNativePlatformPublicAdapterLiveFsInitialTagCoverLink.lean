-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTag
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomLink
/-! Server producer coverage uses the actual initial captured dispatch and unchanged byte decision. Local assembly interfaces retain one coupled producer execution and its complete initial client state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (TagState)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open PqxdhCorrelatedExpand (RootSpec)
open PqxdhCorrelatedExtractFamily (Message)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (budget : PqxdhDeploymentInterface.Budget)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

open RegistrationNativePlatformPublicAdapterLiveFsInitialTag
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom (rootTag)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (lastOf)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (uniformRun logged)
open PqxdhKemIndCca
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared

/-- Every token in the same captured initial Build view has an actual matching Accept producer and tag. -/
def DispatchTags (before : StateGI RootT source KemSK) (entries : List Entry) : Prop :=
  ∀ held, before.selected = some held → ∀ root, held.view.tokens held.session = some root →
    ∃ entry ∈ entries, entry.binding.handle = held.session ∧ root.2 = rootTag entry.binding.root

/-- One fixed preparation retains the complete initial tagged client and actual uniform root cache. -/
noncomputable def taggedUniformI (previous : P) (ready : Ready) (target : Session) (bit : Bool) (prepared : Prepared KemSK) :=
  (simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl
    ((simulateQ (initialTaggedStack setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
      target.2.val prepared.pairs prepared.publicKey prepared.challenge target.1.val ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target)
      (some target.2.val) bit) (adversary ready.initial.public)).run
      (initialClientGI, (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold
        (RegistrationNativeKemServerState.project ready.initial.state, previous), fun _ => none)))).run ∅

/-- The actual initial source handler runs against the same selected producer monitor, retaining full states. -/
noncomputable def libClientI (previous : P) (ready : Ready) (target : Session) (bit : Bool) (prepared : Prepared KemSK)
    (candidate : MlKemSharedSecret) (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
      configuration ready.initial.created ready.initial.credential target.2.val prepared.pairs prepared.publicKey prepared.challenge candidate target.1.val)
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopPolicy ready.initial.created ready.initial.credential target)
      (some target.2.val) bit) (adversary ready.initial.public)).run
      RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState.initial)).run
    (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((RegistrationNativeSecretWordKemPool.empty, none), [])),
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [])), ⟨none, none, []⟩), [])

variable [AdapterServerConstructorPrimitive.Standard]
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
local notation "startup" => RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}

/-- Coupling is a local assembly interface on the same full actual initial and producer result. -/
def CouplingI (bit : Bool) : Prop :=
  ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ target : Session, ∀ prepared : Prepared KemSK,
    prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2) →
    ∀ y ∈ support (taggedUniformI configuration budget adversary previous ready target bit prepared),
      ∃ candidate roots, ∃ result ∈ support (libClientI configuration budget adversary previous ready target bit prepared candidate roots),
        result.1.1 = y.1.1 ∧ projI result.1.2 = projCI Prod.fst y.1.2.1 ∧ DispatchTags y.1.2.1 result.2.2

/-- Producer admission and transcript receipts refer to the same actual initial source execution. -/
def LibLiveI (bit : Bool) : Prop :=
  ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ target : Session, ∀ prepared : Prepared KemSK, ∀ candidate roots,
    ∀ result ∈ support (libClientI configuration budget adversary previous ready target bit prepared candidate roots),
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.GoodHistory (n := n) configuration
        ready.initial.created ready.initial.credential target.2.val prepared.pairs prepared.publicKey prepared.challenge candidate target.1.val result.2.2 ∧
      ∀ entry ∈ result.2.2, RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted entry.binding.root.original ∧
        ∃ raw, PqxdhDeploymentTranscript.acceptOf (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix result.1.2.transcript) entry.binding.handle = some raw ∧
          PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonical) raw =
            some (RegistrationRootInput.candidate entry.binding.context.packet) ∧
          RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal RegistrationNativeConcreteCodec.wire
            (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix result.1.2.transcript) entry.binding.handle = some entry.ordinal ∧
          PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate entry.binding.context.packet) =
            some (RegistrationRootInput.identity entry.binding.context.authenticated.registration,
              RegistrationRootInput.keys entry.binding.context.authenticated.registration)

/-- Key alignment uses the actual frozen initial opening, never an equality assumption on public keys. -/
def KeyAlignI (bit : Bool) : Prop :=
  ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ target : Session, ∀ prepared : Prepared KemSK,
    prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2) → ∀ candidate roots,
    ∀ result ∈ support (libClientI configuration budget adversary previous ready target bit prepared candidate roots),
      ∀ held, result.1.2.selected = some held → ∀ key,
        (held.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic)[target.2.val]? = some key → key = prepared.publicKey

/-- Successful initial byte decisions designate a coordinate in the same actual private root-query log. -/
def TagCoverI (bit : Bool) : Prop :=
  ∀ packet ∈ support startup, ∀ ready, packet.val.1.ready = some ready → ∀ target winning,
    ∀ result ∈ support (uniformRun (logged (initialTagged (n := n) configuration budget adversary guess previous ready target bit winning))),
      result.1.1 = true → ∃ message, result.1.2 = some message ∧ message ∈ result.2
#guard_full_output_values taggedUniformI includes [initialTaggedStack]
#guard_full_output_values libClientI includes [RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.DispatchTags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.DispatchTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.taggedUniformI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.taggedUniformI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.libClientI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.libClientI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.CouplingI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.CouplingI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.LibLiveI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.LibLiveI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.KeyAlignI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.KeyAlignI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.TagCoverI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.TagCoverI
