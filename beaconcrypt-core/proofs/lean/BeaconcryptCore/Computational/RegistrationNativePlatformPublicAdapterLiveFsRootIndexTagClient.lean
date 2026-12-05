-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClientStack
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionExpand
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelPreparedLog
/-! The provenance-tagged root client of the live forward-secrecy game and its two structural laws.

For one ready startup packet, a session `σ` and a winning flag `w`, `tagged ready σ w` runs the same KEM preparation and the same adversary as the literal F19 root client `LiveFsKemExecution.rootClient`, but through the tagged stack of `RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClientStack`: the Root-generic client of `LiveFsHandleClient` whose roots carry the family coordinate they came from, over the tag-reporting wrapper of the indexed Word service. It returns the original decision (the `decisionG` of the projected client state, which is the literal `clientDecision`) and the tag of the origin of the head snapshot, the snapshot the witness reads. `taggedKind` returns in addition the kind (Server or Beacon) of that origin.

`tag_erase` proves the source obligation `TagErase`: forgetting the tag gives back exactly the literal root client (a source equation, no premise). `tags_logged` proves that on every supported run, under the private root-query log and in particular under the uniform root oracle, a returned tag is a logged root-family coordinate: the private log of the tagged run is exactly the coordinate list of its Word trace, and an invariant of the tagged stack (`run_inv`) keeps every tag held in client roots, snapshot origins and the ghost token table inside that list. `win_origin` proves that a winning decision always has a head snapshot origin, so the Server/Beacon case split of `TagCover` is a split of an observable outcome. `TagCover` itself (the tag of a winning run is present) is the remaining provenance obligation of the Server and Beacon atom joins.

For the root-pinning step the module also states the projections of the tagged stack to the literal stacks: the literal stack of `clientLedger` over the indexed Word service is the projection of the tagged stack (`literal_projection`), also with any root oracle stacked below both Word services (`pinned_projection`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient
open ratchet (RatchetChain)
open PqxdhKemIndCca
open PqxdhCorrelatedExtractFamily (Message)
open PqxdhCorrelatedExpand (RootSpec)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope isSend)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Info Roots)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (Snapshot mapSnapshot asView)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (labels)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog (handler)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (lastFixed)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (Report TagSpec TagState Logged)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (logged uniformRun)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply stack_run)

local notation "codecP" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

/-! ### The tag invariant of the tagged stack -/

section Invariant
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The tag of the origin of the head snapshot (the snapshot the witness reads). -/
def headTag (s : StateG RootT source KemSK) : Option Message :=
  s.snapshots.head?.bind fun snapshot => snapshot.origin.bind fun info => info.root.2

/-- The kind (Server or Beacon) of the origin of the head snapshot. -/
def headKind (s : StateG RootT source KemSK) : Option RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind :=
  s.snapshots.head?.bind fun snapshot => snapshot.origin.map Info.kind

private theorem head_tag_mem (z : StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (inv : TagInv z) (m : Message) (tagged : headTag z.1 = some m) : m ∈ labels z.2.1.2.2 := by
  unfold headTag at tagged
  cases hs : z.1.snapshots with
  | nil => simp [hs] at tagged
  | cons snapshot rest =>
    simp only [hs, List.head?_cons, Option.bind_some, Option.bind_eq_some_iff] at tagged
    obtain ⟨info, found, held⟩ := tagged
    exact inv.2.2 snapshot (by simp [hs]) info found m held

private theorem logged_map {α β : Type} (f : α → β) (client : OracleComp RootSpec α) :
    logged (f <$> client) = Prod.map f id <$> logged client := by
  unfold logged
  rw [simulateQ_map, StateT.run_map]
  rfl

end Invariant

/-! ### Projections of the tagged stack to the literal stacks -/

section Projection
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)

local notation "service" => RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected pairs publicKey challenge selectedAccept
local notation "W" => wordT setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy

/-- The literal stack of `clientLedger` over the indexed Word service is, up to `proj1`, the projection of the tagged stack started at any tagged state that projects to the same generic state. -/
theorem literal_projection (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) {α : Type}
    (oa : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) α)
    (s : ClientState n source KemSK) (sT : StateG RootT source KemSK) (agree : proj1 s = projC Prod.fst sT)
    (x : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (Prod.map proj1 id) <$> (simulateQ (stack (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger
        crypto created credential policy refused serverKid bounds) service) oa).run (s, x.1) =
      Prod.map id (Prod.map (projC Prod.fst) Prod.fst) <$>
        (simulateQ (taggedStack setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy
          crypto serverKid bounds refused) oa).run (sT, x) := by
  rw [stack_erase, stack_lower_base _ (ledgerG lastFixed crypto serverKid bounds refused) (lower created credential policy) proj1
    (fun t s => ledger_source crypto created credential policy refused serverKid bounds t s), agree]

/-- The same projection with any root oracle `root` stacked below both Word services (the three-level stacks of the root-pinning step). -/
theorem pinned_projection {m : Type → Type} [Monad m] [LawfulMonad m] {ρ : Type} (root : QueryImpl RootSpec (StateT ρ m))
    (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat) {α : Type}
    (oa : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) α)
    (s : ClientState n source KemSK) (sT : StateG RootT source KemSK) (agree : proj1 s = projC Prod.fst sT)
    (x : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) (r : ρ) :
    Prod.map id (Prod.map proj1 id) <$> (simulateQ (stack (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger
        crypto created credential policy refused serverKid bounds) (stack service root)) oa).run (s, (x.1, r)) =
      Prod.map id (Prod.map (projC Prod.fst) (Prod.map Prod.fst id)) <$>
        (simulateQ (stack (ledgerG lastOf crypto serverKid bounds refused) (stack W root)) oa).run (sT, (x, r)) := by
  have word : ∀ q (y : TagState (n := n) (source := source) (P := P) (KemSK := KemSK) × ρ),
      Prod.map id (Prod.map Prod.fst id) <$> (simulateQ (stack W root) (tauT q)).run y =
        (simulateQ (stack service root) (lower created credential policy q)).run (Prod.map Prod.fst id y) := by
    intro q y
    obtain ⟨y, r'⟩ := y
    rw [Prod.map_apply, id_eq]
    have flatW : ∀ {β σ : Type} {ι : Type} {spec : OracleSpec ι} (word : QueryImpl spec (StateT σ (OracleComp RootSpec)))
        (work : OracleComp spec β) (z : σ),
        (simulateQ (stack word root) work).run (z, r') =
          (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ root ((simulateQ word work).run z)).run r' := by
      intro β σ ι spec word work z
      rw [stack_run, Functor.map_map]
      exact (id_map _).symm
    rw [flatW, flatW, ← word_erase setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy q y,
      simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map]
    rfl
  rw [stack_lower_base _ (ledgerG lastFixed crypto serverKid bounds refused) (lower created credential policy) proj1
    (fun t s => ledger_source crypto created credential policy refused serverKid bounds t s), agree,
    stack_realize (ledgerG lastFixed crypto serverKid bounds refused) (ledgerG lastOf crypto serverKid bounds refused) tauT
      (projC Prod.fst) (fun t s => ledger_realize Prod.fst Prod.fst lastOf lastOf_compat crypto serverKid bounds refused t s)
      (fun q => simulateQ (stack service root) (lower created credential policy q)) (stack W root) (Prod.map Prod.fst id) word oa sT (x, r)]
  rfl

end Projection

#guard_full_output_values literal_projection includes [stack_erase, stack_lower_base,
  RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledger_source]
#guard_full_output_values pinned_projection includes [stack_realize, stack_lower_base, word_erase]

/-! ### The tagged run of one KEM selection -/

section Run
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (count : Nat) (selected : Fin (count + 1)) (selectedAccept : Nat)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
variable (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
variable {α : Type} (adversary : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) α) (native : Native (n := n) (source := source) (P := P))

/-- The tagged run for one KEM selection: the literal KEM preparation, then the adversary against the tagged stack over the indexed Word service, from the literal initial states; it returns the adversary output and the final tagged client and Word states. -/
noncomputable def taggedRun :
    OracleComp RootSpec (α × (StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK))) := do
  let prepared ← PqxdhCorrelatedExpand.rootCoins (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected)
  (simulateQ (taggedStack setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept
    created credential policy crypto serverKid bounds refused) adversary).run
    (initialT, (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none))

/-- Erasure of the tagged run: for a decision that reads only the projected client state, the tagged run gives back the literal prepared root client of the literal template client with the same decision. -/
theorem run_erase (decide : α × StateG RatchetChain source KemSK → Bool) :
    (fun z => decide (z.1, projC Prod.fst z.2.1)) <$>
        taggedRun setup checks ambient count selected selectedAccept created credential policy crypto serverKid bounds refused adversary
          native =
      RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client setup checks ambient count selected selectedAccept native (do
        let result ← (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger crypto created credential
          policy refused serverKid bounds) adversary).run ClientState.initial
        pure (decide (result.1, proj1 result.2))) := by
  unfold taggedRun RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client
  rw [map_bind]
  apply bind_congr
  intro prepared
  simp only [PqxdhCorrelatedExpand.rootCoins, OracleComp.liftComp_pure, pure_bind]
  rw [bind_pure_comp, simulateQ_map, StateT.run_map, stack_run, Functor.map_map, Functor.map_map]
  have projected := literal_projection setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge
    selectedAccept created credential policy crypto serverKid bounds refused adversary ClientState.initial initialT rfl
    (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none)
  calc _ = (fun v => decide (v.1, v.2.1)) <$> (Prod.map id (Prod.map (projC Prod.fst) Prod.fst) <$>
        (simulateQ (taggedStack setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept
          created credential policy crypto serverKid bounds refused) adversary).run
          (initialT, (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none))) := by
        rw [Functor.map_map]
        rfl
    _ = _ := by
        rw [← projected, Functor.map_map]
        rfl

/-- On every supported logged tagged run, the final state satisfies the tag invariant and the private root-query log is exactly the coordinate list of the final Word trace. -/
theorem run_logged : ∀ z ∈ support (logged (taggedRun setup checks ambient count selected selectedAccept created credential policy
    crypto serverKid bounds refused adversary native)), TagInv z.1.2 ∧ z.2 = labels z.1.2.2.1.2.2 := by
  intro z hz
  unfold logged taggedRun at hz
  rw [simulateQ_bind, StateT.run_bind, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.coins_log, bind_map_left,
    mem_support_bind_iff] at hz
  obtain ⟨prepared, -, hz⟩ := hz
  have tracks : (simulateQ handler ((simulateQ (taggedStack setup checks ambient selected.val prepared.pairs prepared.publicKey
      prepared.challenge selectedAccept created credential policy crypto serverKid bounds refused) adversary).run
      (initialT, (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none)))).run [] =
      (fun r => (r, labels r.2.2.1.2.2)) <$> (simulateQ (taggedStack setup checks ambient selected.val prepared.pairs
        prepared.publicKey prepared.challenge selectedAccept created credential policy crypto serverKid bounds refused) adversary).run
        (initialT, (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, fun _ => none)) :=
    stack_tracks setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept created
      credential policy crypto serverKid bounds refused adversary _
  rw [tracks, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨run_inv setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept created
    credential policy crypto serverKid bounds refused adversary _ (initial_inv _) y hy, rfl⟩

private theorem run_tag (y) (hy : y ∈ support (logged (taggedRun setup checks ambient count selected selectedAccept created credential
    policy crypto serverKid bounds refused adversary native))) (m : Message) (tagged : headTag y.1.2.1 = some m) : m ∈ y.2 := by
  obtain ⟨inv, log⟩ := run_logged setup checks ambient count selected selectedAccept created credential policy crypto serverKid bounds
    refused adversary native y hy
  rw [log]
  exact head_tag_mem y.1.2 inv m tagged

/-- Every tag that an output map reads from the head snapshot of a supported uniform-root tagged run is a logged coordinate. -/
theorem run_tags_logged {β : Type} (out : α × (StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) → β)
    (tagOf : β → Option Message) (reads : ∀ y, tagOf (out y) = headTag y.2.1) :
    ∀ z ∈ support (uniformRun (logged (out <$> taggedRun setup checks ambient count selected selectedAccept created credential policy
      crypto serverKid bounds refused adversary native))), ∀ m, tagOf z.1 = some m → m ∈ z.2 := by
  intro z hz m held
  have reached := OracleComp.support_simulateQ_run'_subset _ _ _ hz
  rw [logged_map, support_map] at reached
  obtain ⟨y, hy, rfl⟩ := reached
  rw [Prod.map_fst, reads] at held
  exact run_tag setup checks ambient count selected selectedAccept created credential policy crypto serverKid bounds refused adversary
    native y hy m held

end Run

private theorem witness_origin {Root Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (value : Value × RegistrationNativeLedger.State) (snapshot : Snapshot Root)
    (interpret : Root → RatchetChain) (witness : RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness budget)
    (found : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.witness crypto budget interpret value
      (asView crypto.crypto value.2.ledger.transcript snapshot) = some witness) : snapshot.origin.isSome := by
  cases origin : snapshot.origin with
  | some _ => rfl
  | none =>
    cases depth : snapshot.depth <;>
      simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.witness,
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select, asView,
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.view, origin, depth] at found

/-- A true session decision on a projected tagged state has a head snapshot origin. -/
theorem decision_origin {source : RegistrationNativeMldsa.Source} {KemSK Value : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (σ : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (w : Bool) (value : Value × RegistrationNativeLedger.State)
    (s : StateG RootT source KemSK) (won : decisionG crypto budget filter guess σ w value (projC Prod.fst s) = true) :
    (headKind s).isSome := by
  unfold decisionG at won
  rw [Bool.and_eq_true] at won
  obtain ⟨record, -⟩ := won
  unfold RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord at record
  rw [decide_eq_true_iff] at record
  obtain ⟨τ, -, chosen⟩ := record
  have eligible : RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt (witnessG crypto budget) filter τ value
      (projC Prod.fst s).snapshots (projC Prod.fst s).history = true := by
    cases w
    · simpa using chosen
    · exact RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt_eligibleAt _ filter guess τ _ _ _ (by simpa using chosen)
  obtain ⟨witness, found, -⟩ := RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_target _ filter τ _ _ _ eligible
  unfold witnessG at found
  unfold headKind
  cases hs : s.snapshots with
  | nil => simp [projC, hs] at found
  | cons snapshot rest =>
    simp only [projC, hs, List.map_cons, List.head?_cons, Option.bind_some] at found
    have present := witness_origin crypto budget value (mapSnapshot Prod.fst snapshot) id witness found
    simpa [mapSnapshot, Option.isSome_map] using present

/-! ### The tagged root client of the live game -/

section Source
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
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
variable (budget : PqxdhDeploymentInterface.Budget)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)

local notation "startup" => RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source

/-- The literal F19 root client of one ready startup packet. -/
noncomputable def literalRoot (ready : Ready) (σ : Session) (w : Bool) : OracleComp RootSpec Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsKemExecution.rootClient configuration ready.initial.created ready.initial.credential
    budget filter guess σ w ready.initial.public bounds adversary (RegistrationNativeKemServerState.project ready.initial.state, previous)

/-- Source obligation E (tag erasure): forgetting the provenance tag returns the literal root client. -/
def TagErase (tagged : Ready → Session → Bool → OracleComp RootSpec (Bool × Option Message)) : Prop :=
  ∀ ready σ w, Prod.fst <$> tagged ready σ w = literalRoot configuration bounds adversary budget filter guess previous ready σ w

/-- Source obligation C (tested-root coverage): every supported winning uniform-root outcome of an actual startup has a tag that is a logged family coordinate. -/
def TagCover (tagged : Ready → Session → Bool → OracleComp RootSpec (Bool × Option Message)) : Prop :=
  ∀ packet ∈ support startup, ∀ ready, packet.val.1.ready = some ready → ∀ σ w,
    ∀ z ∈ support (uniformRun (logged (tagged ready σ w))), z.1.1 = true → ∃ m, z.1.2 = some m ∧ m ∈ z.2

/-- The tagged run of one ready packet and session, with exactly the arguments of the literal `rootClient`. -/
noncomputable def taggedFinal (ready : Ready) (σ : Session) :
    OracleComp RootSpec (Value × (StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK))) :=
  taggedRun setup checks (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration
      ready.initial.created ready.initial.credential) budget.create σ.2 σ.1.val ready.initial.created ready.initial.credential
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
    setup.source.crypto ready.initial.public.serverKeyId bounds (some σ.2.val) (adversary ready.initial.public)
    (RegistrationNativeKemServerState.project ready.initial.state, previous)

/-- The tagged root client: the original decision and the tag of the head snapshot origin of the same final tagged client state. -/
noncomputable def tagged (ready : Ready) (σ : Session) (w : Bool) : OracleComp RootSpec (Bool × Option Message) :=
  (fun z => (decisionG setup.source budget filter guess σ w (z.1, z.2.1.ledger) (projC Prod.fst z.2.1), headTag z.2.1)) <$>
    taggedFinal configuration bounds adversary budget previous ready σ

/-- The same run returning in addition the kind of the head snapshot origin. -/
noncomputable def taggedKind (ready : Ready) (σ : Session) (w : Bool) :
    OracleComp RootSpec ((Bool × Option Message) × Option RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind) :=
  (fun z => ((decisionG setup.source budget filter guess σ w (z.1, z.2.1.ledger) (projC Prod.fst z.2.1), headTag z.2.1),
    headKind z.2.1)) <$> taggedFinal configuration bounds adversary budget previous ready σ

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- Forgetting the kind gives back the tagged client. -/
theorem kind_erase (ready : Ready) (σ : Session) (w : Bool) :
    Prod.fst <$> taggedKind configuration bounds adversary budget filter guess previous ready σ w =
      tagged configuration bounds adversary budget filter guess previous ready σ w := by
  unfold taggedKind tagged
  rw [Functor.map_map]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- Source obligation E holds for the tagged client: forgetting the tag gives back exactly the literal F19 root client. -/
theorem tag_erase : TagErase (n := n) configuration bounds adversary budget filter guess previous
    (tagged (n := n) configuration bounds adversary budget filter guess previous) := by
  intro ready σ w
  have template : RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate (n := n) setup.source budget filter guess σ w
      ready.initial.created ready.initial.credential ready.initial.public bounds adversary = (do
        let result ← (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger setup.source.crypto
          ready.initial.created ready.initial.credential
          (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
          (some σ.2.val) ready.initial.public.serverKeyId bounds) (adversary ready.initial.public)).run ClientState.initial
        pure (decisionG setup.source budget filter guess σ w (result.1, (proj1 result.2).ledger) (proj1 result.2))) := by
    unfold RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate
    apply bind_congr
    intro result
    rw [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.decision_source setup.source budget filter guess σ w result result.2]
  unfold tagged literalRoot RegistrationNativePlatformPublicAdapterLiveFsKemExecution.rootClient
  rw [Functor.map_map, template]
  exact run_erase setup checks _ budget.create σ.2 σ.1.val ready.initial.created ready.initial.credential _ setup.source.crypto
    ready.initial.public.serverKeyId bounds (some σ.2.val) (adversary ready.initial.public) _
    (fun v => decisionG setup.source budget filter guess σ w (v.1, v.2.ledger) v.2)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- Every tag returned by a supported uniform-root run of the tagged client is a logged root-family coordinate. -/
theorem tags_logged (ready : Ready) (σ : Session) (w : Bool) :
    ∀ z ∈ support (uniformRun (logged (tagged configuration bounds adversary budget filter guess previous ready σ w))),
      ∀ m, z.1.2 = some m → m ∈ z.2 :=
  run_tags_logged setup checks _ budget.create σ.2 σ.1.val ready.initial.created ready.initial.credential _ setup.source.crypto
    ready.initial.public.serverKeyId bounds (some σ.2.val) (adversary ready.initial.public) _ _ Prod.snd (fun _ => rfl)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- The same for the kind-returning run. -/
theorem kind_tags_logged (ready : Ready) (σ : Session) (w : Bool) :
    ∀ z ∈ support (uniformRun (logged (taggedKind configuration bounds adversary budget filter guess previous ready σ w))),
      ∀ m, z.1.1.2 = some m → m ∈ z.2 :=
  run_tags_logged setup checks _ budget.create σ.2 σ.1.val ready.initial.created ready.initial.credential _ setup.source.crypto
    ready.initial.public.serverKeyId bounds (some σ.2.val) (adversary ready.initial.public) _ _
    (fun y : (Bool × Option Message) × Option RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.Kind => y.1.2) (fun _ => rfl)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A winning (or eligible) decision of a supported uniform-root run always has a head snapshot origin, so its kind is observable. -/
theorem win_origin : ∀ packet ∈ support startup, ∀ ready, packet.val.1.ready = some ready → ∀ σ w,
    ∀ z ∈ support (uniformRun (logged (taggedKind configuration bounds adversary budget filter guess previous ready σ w))),
      z.1.1.1 = true → z.1.2.isSome := by
  intro packet _ ready _ σ w z hz won
  have reached := OracleComp.support_simulateQ_run'_subset _ _ _ hz
  unfold taggedKind at reached
  rw [logged_map, support_map] at reached
  obtain ⟨y, -, rfl⟩ := reached
  exact decision_origin setup.source budget filter guess σ w _ y.1.2.1 won

end Source

#guard_full_output_values run_erase includes [literal_projection]
#guard_full_output_values run_logged includes [stack_tracks, run_inv,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordRootLog.coins_log]
#guard_full_output_values run_tags_logged includes [run_logged]
#guard_full_output_values decision_origin includes [RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_target]
#guard_full_output_values tag_erase includes [run_erase, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.decision_source]
#guard_full_output_values tags_logged includes [run_tags_logged]
#guard_full_output_values kind_tags_logged includes [run_tags_logged]
#guard_full_output_values win_origin includes [decision_origin]
#guard_full_output_values tagged includes [taggedFinal, taggedRun, taggedStack, decisionG, headTag]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.headTag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.headTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.headKind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.headKind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.literal_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.literal_projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.pinned_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.pinned_projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.taggedRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.taggedRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.run_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.run_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.run_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.run_logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.run_tags_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.run_tags_logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.decision_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.decision_origin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.literalRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.literalRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.TagErase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.TagErase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.TagCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.TagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.taggedFinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.taggedFinal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tagged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tagged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.taggedKind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.taggedKind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.kind_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.kind_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tag_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tag_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tags_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tags_logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.kind_tags_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.kind_tags_logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.win_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.win_origin
