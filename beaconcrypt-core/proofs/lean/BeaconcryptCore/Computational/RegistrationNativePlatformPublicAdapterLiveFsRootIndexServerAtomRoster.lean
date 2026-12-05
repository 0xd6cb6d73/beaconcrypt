-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomRosterTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsRead
/-! Server case of the tested-root coverage law, roster/pool alignment: on the producer-monitor run of the literal stopped client (`libClient`), every recorded client snapshot opening has, at each Beacon index below the size of the prepared KEM family, the prepared public key of that index (`RosterPairs`, proved as `roster_pairs`).

The proof keeps one invariant along the run. On the service side, `RootAligned prepared.pairs` (module `…ServerAtomRosterTyped`) states that the public keys of the private symbolic pool rows are the stored Beacon KEM public keys in order and that every pool row below the family size is the prepared pair at its index. The producer monitor erases to the plain root-model Word service on every indexed callback (`LiveFsCellKernelTypedProducerSelected.native_erase`), where `indexed_aligned` keeps the invariant (`service_aligned`). On the client side, every snapshot opening satisfies the `RosterPairs` conclusion: a lowered callback records the opening returned by its own Get (`LiveFsCellKernelTypedProducerClientLow.get_source`), which is the masked native client of an aligned state; private reads keep the snapshots (`ProducerClientRootsRead.client_read_views`). The cold start has no Beacon owner and an empty pool (`initial_beacons`, derived from the supported physical constructor like `ProducerTranscriptStartup.cold`).

The tested Server session's KEM key is the key of the opening roster at the selected creation index; this module shows that this is the prepared key at the same pool index, so the roster index and the pool index never diverge on a reachable run. -/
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
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)

/-- The `RosterPairs` conclusion for one opening roster. -/
def OpeningPairs {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source} (pairs : List (MlKem768PublicKey × KemSK))
    (opening : RegistrationNativeKemServerState.State n source) : Prop :=
  ∀ (index : Nat) key, index < pairs.length →
    (opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic)[index]? = some key → (pairs[index]?).map Prod.fst = some key

/-- The masked native client of an aligned root-model state satisfies the `RosterPairs` conclusion. -/
theorem opening_pairs {n : Nat} {KemSK P Cache : Type} {source : RegistrationNativeMldsa.Source} (pairs : List (MlKem768PublicKey × KemSK))
    (state : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := source) (P := P)) (KemSK := KemSK) × Cache)
    (aligned : RootAligned pairs state) : OpeningPairs pairs (RegistrationNativeKemServerState.mask state.1.1.1) := by
  intro index key within found
  exact aligned_roster pairs _ _ aligned index key within found

section Service
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platformOps : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "ServiceState" => (ModelState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List Entry
local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)
local notation "selectedService" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration created credential
  selected pairs publicKey challenge candidate
local notation "ClientSt" => ClientState n source KemSK
local notation "RecordSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK)
  PqxdhDeploymentInterface.Mode.P

/-- Client snapshots and the service state are aligned. -/
def ClientAligned (client : ClientSt) (state : ServiceState) : Prop :=
  (∀ snapshot ∈ client.snapshots, OpeningPairs pairs snapshot.opening) ∧ RootAligned pairs state.1.1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every indexed callback of the producer monitor keeps the roster/pool alignment of its root-model state. -/
theorem service_aligned (selectedAccept : Nat) (query : (Indexed).Domain) (before : ServiceState) (result : (Indexed).Range query × ServiceState)
    (prior : RootAligned pairs before.1.1) (called : result ∈ support ((selectedService selectedAccept query).run before)) :
    RootAligned pairs result.2.1.1 := by
  have erased := RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.native_erase configuration created credential
    selected pairs publicKey challenge candidate selectedAccept (liftM ((Indexed).query query)) before
  simp only [simulateQ_spec_query] at erased
  have reached : (result.1, result.2.1.1) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
        selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query))
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)).run before.1.1) := by
    rw [← erased, support_map]
    exact ⟨result, called, rfl⟩
  exact indexed_aligned setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
    configuration.agreement.representation created credential configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query) query before.1.1 (result.1, result.2.1.1) prior reached

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem service_program {Value : Type} (selectedAccept : Nat) (work : OracleComp Indexed Value) (before : ServiceState)
    (result : Value × ServiceState) (prior : RootAligned pairs before.1.1)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept) work).run before)) :
    RootAligned pairs result.2.1.1 :=
  OracleComp.simulateQ_run_preserves_inv_of_query (selectedService selectedAccept) (fun state => RootAligned pairs state.1.1)
    (fun query current held next reached => service_aligned configuration created credential selected pairs publicKey challenge candidate
      selectedAccept query current next held reached) work before prior result called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem client_low (selectedAccept : Nat)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (clientBefore : ClientSt) (before : ServiceState)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low × ClientSt) × ServiceState)
    (prior : ClientAligned pairs clientBefore before)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow scope low).run clientBefore)).run before)) :
    ClientAligned pairs result.1.2 result.2 := by
  let opening := RegistrationNativeKemServerState.mask before.1.1.1.1.1
  let masked : ModelState := (((opening, before.1.1.1.1.2), before.1.1.1.2), before.1.1.2)
  let start : ServiceState := ((masked, before.1.2), before.2)
  change result ∈ support ((simulateQ (selectedService selectedAccept) (do
    let opening ← RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient
    let outcome ← liftM ((RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).query
      (.inl (.inl (opening.parsedAccepts, low))))
    pure ((outcome.1, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow scope low outcome.1 outcome.2 opening clientBefore) :
      RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range low × ClientSt))).run before) at called
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient] at called
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source configuration created credential
    selected pairs publicKey challenge candidate selectedAccept before] at called
  simp only [pure_bind, mem_support_bind_iff, mem_support_pure_iff] at called
  obtain ⟨middle, lowCalled, same⟩ := called
  cases same
  have startAligned : RootAligned pairs start.1.1 := prior.2
  refine ⟨?_, service_aligned configuration created credential selected pairs publicKey challenge candidate selectedAccept _ start middle
    startAligned lowCalled⟩
  intro snapshot present
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.note] at present
  split at present
  · exact prior.1 snapshot present
  · split at present
    · rcases List.mem_append.mp present with old | new
      · exact prior.1 snapshot old
      · rw [List.mem_singleton] at new
        subst new
        exact opening_pairs pairs before.1.1 prior.2
    · exact prior.1 snapshot present

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem client_low_program {Value : Type} (selectedAccept : Nat)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value) (clientBefore : ClientSt)
    (before : ServiceState) (result : (Value × ClientSt) × ServiceState) (prior : ClientAligned pairs clientBefore before)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow scope) work).run clientBefore)).run before)) :
    ClientAligned pairs result.1.2 result.2 := by
  induction work using OracleComp.inductionOn generalizing clientBefore before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called; exact prior
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨actual, first, rest⟩ := called
    exact ih actual.1.1 actual.1.2 actual.2 result
      (client_low configuration created credential selected pairs publicKey challenge candidate selectedAccept scope query clientBefore before
        actual prior first) rest

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem client_ledger (selectedAccept : Nat) (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RecordSpec).Domain) (clientBefore : ClientSt) (before : ServiceState)
    (result : ((RecordSpec).Range query × ClientSt) × ServiceState) (prior : ClientAligned pairs clientBefore before)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused serverKid bounds
        query).run clientBefore)).run before)) :
    ClientAligned pairs result.1.2 result.2 := by
  cases query with
  | inl query =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger,
      QueryImpl.mapStateTBase, StateT.run, StateT.mk, bind_pure_comp, simulateQ_map] at called
    change result ∈ support (((fun actual :
      ((RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query × RegistrationNativeLedger.State) × ClientSt =>
      (actual.1.1, { actual.2 with ledger := actual.1.2 })) <$>
      simulateQ (selectedService selectedAccept) ((simulateQ
        (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow
          (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope query clientBefore))
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
          (RegistrationNativeWire.ledgerCodec
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          serverKid bounds .P query).run clientBefore.ledger)).run clientBefore)).run before) at called
    rw [StateT.run_map] at called
    obtain ⟨actual, sampled, rfl⟩ := mem_support_map_peel _ _ called
    exact client_low_program configuration created credential selected pairs publicKey challenge candidate selectedAccept
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope query clientBefore) _ clientBefore before actual prior sampled
  | inr request =>
    obtain ⟨_, snapshots⟩ := RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerClientRootsRead.client_read_views
      configuration created credential selected pairs publicKey challenge candidate selectedAccept policy refused request clientBefore before
      result called
    refine ⟨?_, service_program configuration created credential selected pairs publicKey challenge candidate selectedAccept _ before result
      prior.2 called⟩
    rw [snapshots]
    exact prior.1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete adaptive lowered client keeps its snapshot openings aligned with the prepared pairs. -/
theorem client_program {Value : Type} (selectedAccept : Nat) (crypto : Pqxdh.Crypto)
    (policy : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.Policy n source)
    (refused : Option Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp RecordSpec Value) (clientBefore : ClientSt) (before : ServiceState)
    (result : (Value × ClientSt) × ServiceState) (prior : ClientAligned pairs clientBefore before)
    (called : result ∈ support ((simulateQ (selectedService selectedAccept)
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential policy refused
        serverKid bounds) work).run clientBefore)).run before)) :
    ClientAligned pairs result.1.2 result.2 := by
  induction work using OracleComp.inductionOn generalizing clientBefore before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called; exact prior
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨actual, first, rest⟩ := called
    exact ih actual.1.1 actual.1.2 actual.2 result
      (client_ledger configuration created credential selected pairs publicKey challenge candidate selectedAccept crypto policy refused serverKid
        bounds query clientBefore before actual prior first) rest

end Service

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
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)

local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared
local notation "WorldM" => StateT (PqxdhRecordLiftWorld.State n) ProbComp

/-- K (stronger invariant for `KeyAlign`): every recorded opening's Beacon roster has, at each index below the prepared family size, the prepared KEM public key of that index. -/
def RosterPairs : Prop :=
  ∀ packet : Packet, ∀ ready, packet.val.1.ready = some ready → ∀ σ : Session, ∀ prepared : Prepared KemSK, ∀ candidate roots,
    ∀ r ∈ support (RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.libClient configuration bounds adversary budget previous
        ready σ prepared candidate roots),
      ∀ snapshot ∈ r.1.2.snapshots, ∀ (index : Nat) key, index < prepared.pairs.length →
        (snapshot.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic)[index]? = some key →
        (prepared.pairs[index]?).map Prod.fst = some key

include objects serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The supported physical constructor starts with no Beacon owner. -/
private theorem initial_beacons (packet : Packet) (ready : Ready) (returned : packet.val.1.ready = some ready) :
    ready.initial.state.beacons = [] := by
  let : AdapterBeaconConstructorRequestMonad.Operations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)
  let : CryptoOperations (RustT WorldM) := RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)
  let : ChildOperations (RustT WorldM) := RegistrationNativePlatformPublicAdapterInitialization.children (n := n)
  let : LocalOperations (RustT WorldM) := RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  have supported := (RegistrationNativePlatformPublicAdapterInitializationPhysical.receipt
    setup configuration.generator configuration.view previous identityIndex identifier rng packet).property
  let signing := RegistrationNativePlatformPublicAdapterInitialization.signing (n := n) setup configuration.generator configuration.view
    ensureInit serverEd
  let mldsa := RegistrationNativePlatformPublicAdapterInitialization.mldsa (n := n) configuration.generator configuration.view
    configuration.mlGeneration
  obtain ⟨prepared, nextRng, before, after, _keys, finished⟩ :=
    AdapterServerConstructorRunnerSource.selected setup configuration.generator configuration.view configuration.views objects ensureInit
      signing mldsa identityIndex identifier rng packet.val.1 ready supported returned
  simp only [AdapterServerConstructorInitialized.finish, StateT.run, mem_support_bind_iff] at finished
  obtain ⟨installed, _installed, pinned, _pinned, finished⟩ := finished
  split at finished
  · simp only [mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at finished
    obtain ⟨equal, _after⟩ := finished
    subst ready
    rfl
  · simp only [mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and] at finished

include objects ensureInit serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- `RosterPairs` holds: on every producer-monitor run of the literal stopped client, every recorded opening roster has the prepared public key at each prepared index. -/
theorem roster_pairs : RosterPairs (n := n) configuration identityIndex identifier rng bounds adversary budget previous := by
  intro packet ready returned σ prepared candidate roots r hr snapshot present index key within found
  have empty := initial_beacons configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned
  have start : ClientAligned prepared.pairs (ClientState.initial (n := n) (source := source) (KemSK := KemSK))
      (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((RegistrationNativeSecretWordKemPool.empty, none), [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [])), ⟨none, none, []⟩), []) := by
    refine ⟨?_, ?_⟩
    · intro snapshot present
      simp [ClientState.initial] at present
    · change RosterAligned prepared.pairs [] ready.initial.state.beacons
      rw [empty]
      exact aligned_empty prepared.pairs
  exact (client_program configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey
    prepared.challenge candidate σ.1.val setup.source.crypto
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
    (some σ.2.val) ready.initial.public.serverKeyId bounds (adversary ready.initial.public) ClientState.initial _ r start hr).1
    snapshot present index key within found

end Source

#guard_full_output_values roster_pairs includes [client_program, service_aligned, indexed_aligned, typed_aligned,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.native_erase,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerClientLow.get_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.OpeningPairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.OpeningPairs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.opening_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.opening_pairs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ClientAligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ClientAligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.service_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.service_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.client_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.client_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.RosterPairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.RosterPairs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.roster_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.roster_pairs
