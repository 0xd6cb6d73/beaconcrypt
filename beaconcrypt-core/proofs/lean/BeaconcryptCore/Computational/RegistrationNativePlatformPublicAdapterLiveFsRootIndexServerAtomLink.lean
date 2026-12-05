-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerLiveOccurrence
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscript
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerSelectedAtom
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordFsLink
/-! Server case of the tested-root coverage law `TagCover`, part 1: the link between the provenance-tagged root client and the producer-monitor source world.

The tagged root client (`LiveFsRootIndexTagClient.taggedKind`) runs the live adversary against the tagged client stack under the uniform root oracle; its tag is the root-family coordinate of the head snapshot origin. The producer facts of the existing library (good selected-Accept window, admitted root requests, public Accept receipts, selected atom) live in a different instrumented world: the literal stopped client over the producer monitor `LiveFsCellKernelTypedProducerSelected.service`. This module fixes the interface between the two worlds on the actual objects of the F19 root client.

- `taggedUniform` is the body of `taggedFinal` after the KEM preparation, under the uniform root oracle; `kind_point` shows that every supported logged uniform outcome of `taggedKind` comes from a prepared KEM selection and a supported `taggedUniform` run.
- `libClient` is the producer-monitor run of the literal stopped client at the KEM coordinates of the F19 root client: selected creation `σ.2.val`, selected Accept `σ.1.val`, the prepared pairs, key and challenge, from the cold startup state. The library top theorems fix the selected creation at `σ.1.val`; `lib_live` re-instantiates their generic parents at `σ.2.val` and proves `LibLive`: every producer record is good for the selected Accept window, has an admitted root request, and carries its public Accept bytes, parsed ordinal and authenticated key tuple.
- `ServerTags`, `Coupling` and `KeyAlign` name the two remaining source obligations of the Server case (the coupling of the tagged and producer worlds with the tag invariant, and the alignment of the Beacon roster with the prepared KEM pairs); `ServerCover` is the final Server-case statement. They are definitions only; no statement here assumes them.
- `ordinal_canonical`: the parsed-Accept ordinal does not depend on the canonical frame writer. -/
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

local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

/-- The family coordinate a retained Binding root contributes (the `coordinate` of its WordRead). -/
noncomputable def rootTag (root : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Root) : Option Message :=
  match root.word with
  | .literal _ => none
  | .atom => if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original then
      some (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message root.original) else none

/-- Tag-side relation between the tagged client state and the producer records of the coupled LIB run: a Server-kind snapshot origin sits in a peer scope and carries the coordinate of a producer record with its session handle. -/
def ServerTags {source : RegistrationNativeMldsa.Source} {KemSK : Type} (s : StateG RootT source KemSK) (entries : List Entry) : Prop :=
  ∀ snapshot ∈ s.snapshots, ∀ info : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Info RootT,
    snapshot.origin = some info → info.kind = .server →
      (∃ keyId, snapshot.scope.handle = .peer keyId) ∧
      ∀ handle, info.session = some handle → ∃ entry ∈ entries, entry.binding.handle = handle ∧ info.root.2 = rootTag entry.binding.root

/-- The parsed-Accept ordinal does not depend on the canonical frame writer. -/
theorem ordinal_canonical (wire : RegistrationNativeWire.Wire) (entries : List PqxdhDeploymentInterface.Entry) (session : Nat) :
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
      entries session = RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire entries session := by
  have parses : RegistrationNativePlatformPublicAdapterTargetCoordinates.parses (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) =
      RegistrationNativePlatformPublicAdapterTargetCoordinates.parses wire := by
    funext entry
    unfold RegistrationNativePlatformPublicAdapterTargetCoordinates.parses
    split <;> rfl
  have general : ∀ parsed, RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) session parsed entries =
      RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom wire session parsed entries := by
    induction entries with
    | nil => intro parsed; rfl
    | cons first rest ih =>
      intro parsed
      simp only [RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom, parses, ih]
  exact general 0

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

/-- The final statement of F-WP24a4 (Server case of `TagCover`). -/
def ServerCover : Prop :=
  ∀ packet ∈ support startup, ∀ ready, packet.val.1.ready = some ready → ∀ σ w,
    ∀ z ∈ support (uniformRun (logged (taggedKind (n := n) configuration bounds adversary budget filter guess previous ready σ w))),
      z.1.1.1 = true → z.1.2 = some .server → ∃ m, z.1.1.2 = some m ∧ m ∈ z.2

/-- The tagged stack run of one prepared KEM selection under the uniform root oracle (the body of `taggedFinal` after the KEM preparation). -/
noncomputable def taggedUniform (ready : Ready) (σ : Session) (prepared : Prepared KemSK) :=
  (simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl
    ((simulateQ (taggedStack setup checks (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration
        ready.initial.created ready.initial.credential) σ.2.val prepared.pairs prepared.publicKey prepared.challenge σ.1.val
        ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
        setup.source.crypto ready.initial.public.serverKeyId bounds (some σ.2.val)) (adversary ready.initial.public)).run
      (initialT, (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold
        (RegistrationNativeKemServerState.project ready.initial.state, previous), fun _ => none)))).run ∅

/-- The LIB producer-monitor run of the literal stopped client at the KEM coordinates of the F19 root client (`selected := σ.2.val`, `selectedAccept := σ.1.val`). -/
noncomputable def libClient (ready : Ready) (σ : Session) (prepared : Prepared KemSK) (candidate : MlKemSharedSecret)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
      configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val)
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger setup.source.crypto
      ready.initial.created ready.initial.credential
      (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
      (some σ.2.val) ready.initial.public.serverKeyId bounds) (adversary ready.initial.public)).run ClientState.initial)).run
    (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((RegistrationNativeSecretWordKemPool.empty, none), [])),
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [])), ⟨none, none, []⟩), [])

/-- Obligation C (coupling and tag invariant): every supported tagged uniform run has a supported LIB run with the same adversary output and byte client state, related by `ServerTags`. -/
def Coupling : Prop :=
  ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ σ : Session, ∀ prepared : Prepared KemSK,
    prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create σ.2) →
    ∀ y ∈ support (taggedUniform configuration bounds adversary budget previous ready σ prepared),
      ∃ candidate roots, ∃ r ∈ support (libClient configuration bounds adversary budget previous ready σ prepared candidate roots),
        r.1.1 = y.1.1 ∧ proj1 r.1.2 = projC Prod.fst y.1.2.1 ∧ ServerTags y.1.2.1 r.2.2

/-- Obligation L (LIB at the F19 coordinates): producer records of the LIB run are good, admitted and carry their transcript receipts. -/
def LibLive : Prop :=
  ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ σ : Session, ∀ prepared : Prepared KemSK, ∀ candidate roots,
    ∀ r ∈ support (libClient configuration bounds adversary budget previous ready σ prepared candidate roots),
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerWindow.GoodHistory (n := n) configuration
        ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val r.2.2 ∧
      ∀ entry ∈ r.2.2, RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted entry.binding.root.original ∧
        ∃ raw, PqxdhDeploymentTranscript.acceptOf r.1.2.ledger.ledger.transcript entry.binding.handle = some raw ∧
          PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonical) raw =
            some (RegistrationRootInput.candidate entry.binding.context.packet) ∧
          RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal RegistrationNativeConcreteCodec.wire
            r.1.2.ledger.ledger.transcript entry.binding.handle = some entry.ordinal ∧
          PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate entry.binding.context.packet) =
            some (RegistrationRootInput.identity entry.binding.context.authenticated.registration,
              RegistrationRootInput.keys entry.binding.context.authenticated.registration)

/-- Obligation K (key alignment): in every LIB run, the roster key of Beacon creation `σ.2` in any client snapshot is the prepared selected KEM key. -/
def KeyAlign : Prop :=
  ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ σ : Session, ∀ prepared : Prepared KemSK,
    prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create σ.2) → ∀ candidate roots,
    ∀ r ∈ support (libClient configuration bounds adversary budget previous ready σ prepared candidate roots),
      ∀ snapshot ∈ r.1.2.snapshots, ∀ key,
        (snapshot.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic)[σ.2.val]? = some key → key = prepared.publicKey

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- Unfolding the kind-returning tagged client: every supported logged uniform outcome comes from a prepared KEM selection and a supported tagged uniform run. -/
theorem kind_point (ready : Ready) (σ : Session) (w : Bool)
    (z : ((Bool × Option Message) × Option RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind) × List Message)
    (hz : z ∈ support (uniformRun (logged (taggedKind (n := n) configuration bounds adversary budget filter guess previous ready σ w)))) :
    ∃ prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create σ.2),
      ∃ y ∈ support (taggedUniform configuration bounds adversary budget previous ready σ prepared),
        z.1 = ((decisionG setup.source budget filter guess σ w (y.1.1, y.1.2.1.ledger) (projC Prod.fst y.1.2.1), headTag y.1.2.1),
          headKind y.1.2.1) := by
  have forget : Prod.fst <$> logged (taggedKind (n := n) configuration bounds adversary budget filter guess previous ready σ w) =
      taggedKind (n := n) configuration bounds adversary budget filter guess previous ready σ w :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_forget _ []
  have first : z.1 ∈ support (uniformRun (taggedKind (n := n) configuration bounds adversary budget filter guess previous ready σ w)) := by
    rw [← forget]
    unfold uniformRun at hz ⊢
    rw [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, support_map]
    rw [StateT.run'_eq, support_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, hx, rfl⟩
  unfold uniformRun taggedKind RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.taggedFinal
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.taggedRun at first
  rw [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map, support_map] at first
  obtain ⟨x, hx, same⟩ := first
  rw [simulateQ_bind, StateT.run_bind, RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.coins, bind_map_left,
    mem_support_bind_iff] at hx
  obtain ⟨prepared, hprepared, hy⟩ := hx
  exact ⟨prepared, hprepared, x, hy, same.symm⟩

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Obligation L holds: the LIB producer facts re-instantiated at the F19 coordinates `selected := σ.2.val`, `selectedAccept := σ.1.val`. -/
theorem lib_live : LibLive (n := n) configuration identityIndex identifier rng bounds adversary budget previous := by
  intro packet ready returned σ prepared candidate roots r hr
  have cold := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelStartupHistory.startup_aligned
    setup configuration.generator configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration
    previous identityIndex identifier rng packet ready returned (RegistrationNativeSecretWordKemPool.empty, none) ∅ roots
  have initial : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsLow.Invariant (setup := setup)
      ClientState.initial
      (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((RegistrationNativeSecretWordKemPool.empty, none), [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [])), ⟨none, none, []⟩), []) := by
    refine ⟨⟨cold, ?_, rfl⟩, ?_, ?_⟩
    · simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Covered]
    · intro owner info found
      simp [ClientState.initial] at found
    · intro snapshot present
      simp [ClientState.initial] at present
  have counters := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptStartup.cold
    setup configuration.generator configuration.view configuration.views objects ensureInit serverEd configuration.mlGeneration
    previous identityIndex identifier rng packet ready returned
  have history : RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.Invariant (KemSK := KemSK)
      ClientState.initial
      (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((RegistrationNativeSecretWordKemPool.empty, none), [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [])), ⟨none, none, []⟩), []) := by
    refine ⟨rfl, ?_⟩
    change RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.History RegistrationNativeConcreteCodec.wire
      [] [] ready.initial.state.parsedAccepts ready.initial.state.server.sessions.length
    simpa only [counters.1, counters.2, List.length_nil] using
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptHistory.empty RegistrationNativeConcreteCodec.wire
  have maintained := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.client_program configuration
    ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val
    setup.source.crypto (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
    (some σ.2.val) ready.initial.public.serverKeyId bounds (adversary ready.initial.public) ClientState.initial _ r initial history hr
  have good := (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger.client_program_joint configuration
    ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val
    setup.source.crypto (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
    (some σ.2.val) ready.initial.public.serverKeyId bounds (adversary ready.initial.public) ClientState.initial _ r
    (by intro entry absent; simp at absent) (fun _ => rfl) hr).1
  have authenticated := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationIndexed.program_invariant
    configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val
    _ _ r (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationState.empty setup.source.crypto) hr
  refine ⟨good, ?_⟩
  intro entry present
  have admitted := (RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerOccurrence.first_bounded
    r.2.1.1.1.2.2 r.2.1.2 r.2.2 entry present maintained.1.1.2.2 maintained.1.1.1.2.1 maintained.1.1.2.1
    r.2.1.1.1.2.2.length le_rfl).1
  obtain ⟨raw, accepted, decoded, ordinal⟩ := maintained.2.2.receipts entry present
  have retained : entry.binding ∈ r.2.1.2.retained :=
    Eq.mp (congrArg (fun values => entry.binding ∈ values) maintained.1.1.2.2) (List.mem_map.mpr ⟨entry, present, rfl⟩)
  exact ⟨admitted, raw, accepted,
    RegistrationNativeKemPublicTarget.candidate_read canonical raw entry.binding.context.packet
      (by simpa only [RegistrationNativeWire.readInit, RegistrationNativePlatformOrdinaryExperiment.canonicalWire] using decoded),
    ordinal, authenticated.2 entry.binding retained⟩

end Source

#guard_full_output_values lib_live includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLedger.client_program_joint,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptLedgerHistory.client_program,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerTranscriptAuthenticationIndexed.program_invariant,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerOccurrence.first_bounded,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelStartupHistory.startup_aligned]
#guard_full_output_values kind_point includes [RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.coins,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog.program_forget]
#guard_full_output_values libClient includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service,
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger]
#guard_full_output_values taggedUniform includes [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.taggedStack,
  PqxdhCorrelatedExpandHybrid.uniformImpl]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.rootTag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.rootTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ServerTags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ServerTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ordinal_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ordinal_canonical

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ServerCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ServerCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.taggedUniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.taggedUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.libClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.libClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.Coupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.Coupling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.LibLive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.LibLive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.KeyAlign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.KeyAlign

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.kind_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.kind_point

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.lib_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.lib_live
