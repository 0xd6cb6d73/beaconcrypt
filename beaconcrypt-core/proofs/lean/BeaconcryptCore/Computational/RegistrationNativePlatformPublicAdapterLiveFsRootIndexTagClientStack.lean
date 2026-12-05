-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClientNatural
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord
/-! The provenance-tagged stack of the live forward-secrecy root client: the Root-generic client of `LiveFsHandleClient` with tagged roots over a tagged Word service built on the tag-reporting wrapper of `LiveFsRootIndexTagWord`.

The tagged Word service `wordT` answers the view interface `VSpec RootT ObsT` of the generic client: a view is the byte view of the opening state (one getter callback through the wrapper) whose token roots carry the wrapper's ghost token tags; a low callback is the wrapper's low callback, whose observation is the byte observation together with the callback's own report; reads and KEM reveals are the byte lowering through the wrapper. Provenance is therefore always a trace position, never a byte comparison.

Erasure: forgetting tags and reports gives back the lowered byte Word service per query (`word_erase`), so the whole tagged stack `taggedStack` projects to the generic byte stack (`stack_erase`). Logging: the private root-query log of the whole tagged stack is exactly the coordinate list of its Word trace (`word_tracks`, `stack_tracks`). Invariant: along every supported run, every tag held in a client root, a snapshot origin or the ghost token table is a coordinate of the current Word trace (`TagInv`, `run_inv`, `initial_inv`). -/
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
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (labels)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelRootLog (handler)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (lastFixed)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (Report TagSpec TagState Logged)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Info Roots)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply stack_run)

local notation "codecP" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}


variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)

local notation "service" => RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected pairs publicKey challenge selectedAccept
local notation "wrap" => RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.wrapper setup checks ambient selected pairs publicKey challenge selectedAccept
local notation "forget" => RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.forget (n := n) (source := source) (KemSK := KemSK)

/-- The tagged Word service: byte lowering through the tag-reporting wrapper, with tagged token roots and tagged low observations. -/
noncomputable def wordT : QueryImpl (VSpec RootT ObsT source KemSK)
    (StateT (TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) (OracleComp RootSpec))
  | .view => fun s => (fun z => (tagView z.2.2 z.1, z.2)) <$>
      (simulateQ wrap (simulateQ forget (lower created credential policy .view))).run s
  | .low parsed query => fun s => (fun z => ((z.1.1.1, (z.1.1.2, z.1.2)), z.2)) <$> (wrap (.inl (.inl (parsed, query)))).run s
  | .read transcript request => simulateQ wrap (simulateQ forget (lower created credential policy (.read transcript request)))
  | .kem handle => simulateQ wrap (simulateQ forget (lower created credential policy (.kem handle)))

local notation "W" => wordT setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy

private theorem view_run (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (W .view).run s = (fun z : View RatchetChain × TagState (n := n) (source := source) (P := P) (KemSK := KemSK) =>
      (tagView z.2.2 z.1, z.2)) <$> (simulateQ wrap (simulateQ forget (lower created credential policy .view))).run s := rfl

private theorem low_run (parsed : Nat) (query : Low.Domain) (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (W (.low parsed query)).run s =
      (fun z : ((Low.Range query × Obs) × Report) × TagState (n := n) (source := source) (P := P) (KemSK := KemSK) =>
        ((z.1.1.1, (z.1.1.2, z.1.2)), z.2)) <$> (wrap (.inl (.inl (parsed, query)))).run s := rfl

/-- Per query, forgetting tags, reports and the token table recovers the lowered byte Word service. -/
theorem word_erase (query : (VSpec RatchetChain Obs source KemSK).Domain) (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id Prod.fst <$> (simulateQ W (tauT query)).run s = (simulateQ service (lower created credential policy query)).run s.1 := by
  cases query with
  | view =>
    simp only [tauT, tauG, simulateQ_map, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_map, Functor.map_map]
    rw [← RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_erase setup checks ambient selected pairs publicKey
      challenge selectedAccept (lower created credential policy .view) s]
    rw [view_run, Functor.map_map]
    congr 1
    funext z
    simp [mapView_tag]
  | low parsed query =>
    simp only [tauT, tauG, simulateQ_map, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_map, Functor.map_map, lower]
    rw [← RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.erase setup checks ambient selected pairs publicKey
      challenge selectedAccept (.inl (.inl (parsed, query))) s]
    rw [low_run, Functor.map_map]
    rfl
  | read transcript request =>
    simp only [tauT, tauG, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_erase setup checks ambient selected pairs publicKey
      challenge selectedAccept _ s
  | kem handle =>
    simp only [tauT, tauG, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_erase setup checks ambient selected pairs publicKey
      challenge selectedAccept _ s

/-- The tagged stack: the generic client with tagged roots over the tagged Word service. -/
noncomputable def taggedStack (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P)
      (StateT (StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) (OracleComp RootSpec)) :=
  stack (ledgerG lastOf crypto serverKid bounds refused) W

/-- The whole tagged stack projects to the generic byte stack over the lowered byte Word service. -/
theorem stack_erase (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) {α : Type}
    (oa : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) α)
    (s : StateG RootT source KemSK) (x : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (Prod.map (projC Prod.fst) Prod.fst) <$>
        (simulateQ (taggedStack setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy
          crypto serverKid bounds refused) oa).run (s, x) =
      (simulateQ (stack (ledgerG lastFixed crypto serverKid bounds refused)
        (fun q => simulateQ service (lower created credential policy q))) oa).run (projC Prod.fst s, x.1) :=
  stack_realize (ledgerG lastFixed crypto serverKid bounds refused) (ledgerG lastOf crypto serverKid bounds refused) tauT
    (projC Prod.fst) (fun t s => ledger_realize Prod.fst Prod.fst lastOf lastOf_compat crypto serverKid bounds refused t s)
    (fun q => simulateQ service (lower created credential policy q)) W Prod.fst
    (word_erase setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy) oa s x


/-! ### Private root-query logging of the tagged stack -/


/-- Every tagged Word callback logs exactly the coordinates it appends to the Word trace. -/
theorem word_tracks (query : (VSpec RootT ObsT source KemSK).Domain) (s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ handler ((W query).run s)).run (labels s.1.2.2) = (fun r => (r, labels r.2.1.2.2)) <$> (W query).run s := by
  cases query with
  | view =>
    rw [view_run]
    exact map_tracks (fun z : View RatchetChain × TagState (n := n) (source := source) (P := P) (KemSK := KemSK) =>
      (tagView z.2.2 z.1, z.2))
      (fun s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK) => labels s.1.2.2)
      (fun s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK) => labels s.1.2.2) (fun _ => rfl) _ _
      (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_log setup checks ambient selected pairs publicKey
        challenge selectedAccept _ s)
  | low parsed query =>
    rw [low_run]
    exact map_tracks (fun z : ((Low.Range query × Obs) × Report) × TagState (n := n) (source := source) (P := P) (KemSK := KemSK) =>
      ((z.1.1.1, (z.1.1.2, z.1.2)), z.2))
      (fun s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK) => labels s.1.2.2)
      (fun s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK) => labels s.1.2.2) (fun _ => rfl) _ _
      (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.query_log setup checks ambient selected pairs publicKey
        challenge selectedAccept (.inl (.inl (parsed, query))) s)
  | read transcript request =>
    exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_log setup checks ambient selected pairs publicKey
      challenge selectedAccept _ s
  | kem handle =>
    exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_log setup checks ambient selected pairs publicKey
      challenge selectedAccept _ s

/-- The private root-query log of the whole tagged stack is exactly the coordinate list of its Word trace. -/
theorem stack_tracks (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) {α : Type}
    (oa : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) α)
    (z : StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    (simulateQ handler ((simulateQ (taggedStack setup checks ambient selected pairs publicKey challenge selectedAccept created
        credential policy crypto serverKid bounds refused) oa).run z)).run (labels z.2.1.2.2) =
      (fun r => (r, labels r.2.2.1.2.2)) <$> (simulateQ (taggedStack setup checks ambient selected pairs publicKey challenge
        selectedAccept created credential policy crypto serverKid bounds refused) oa).run z := by
  unfold taggedStack
  refine program_tracks _ (fun z : StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK) =>
    labels z.2.1.2.2) ?_ oa z
  intro t z
  obtain ⟨sc, sw⟩ := z
  rw [stack_apply]
  exact map_tracks (fun z : (_ × StateG RootT source KemSK) × TagState (n := n) (source := source) (P := P) (KemSK := KemSK) =>
      (z.1.1, (z.1.2, z.2)))
    (fun s : TagState (n := n) (source := source) (P := P) (KemSK := KemSK) => labels s.1.2.2)
    (fun z : StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK) => labels z.2.1.2.2)
    (fun _ => rfl) _ _
    (program_tracks W (fun s => labels s.1.2.2)
      (word_tracks setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy) _ sw)

/-! ### The tag invariant of the tagged stack -/

/-- Every tag held in a client root or a snapshot origin is in `S`. -/
def TagsIn (S : List Message) (s : StateG RootT source KemSK) : Prop :=
  (∀ owner info, s.roots owner = some info → ∀ m, info.root.2 = some m → m ∈ S) ∧
    ∀ snapshot ∈ s.snapshots, ∀ (info : Info RootT), snapshot.origin = some info → ∀ m, info.root.2 = some m → m ∈ S

/-- The tag invariant: token tags and client tags are coordinates of the current Word trace. -/
def TagInv (z : StateG RootT source KemSK × TagState (n := n) (source := source) (P := P) (KemSK := KemSK)) : Prop :=
  Logged z.2 ∧ TagsIn (labels z.2.1.2.2) z.1

private theorem tags_mono {S S' : List Message} (s : StateG RootT source KemSK) (held : TagsIn S s)
    (sub : ∀ m ∈ S, m ∈ S') : TagsIn S' s :=
  ⟨fun owner info found m tagged => sub m (held.1 owner info found m tagged),
    fun snapshot inside info found m tagged => sub m (held.2 snapshot inside info found m tagged)⟩

private theorem labels_grow {T : Type} {trace trace' : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead T KemSK)}
    (grow : ∃ suffix, trace' = trace ++ suffix) : ∀ m ∈ labels trace, m ∈ labels trace' := by
  obtain ⟨suffix, rfl⟩ := grow
  intro m inside
  simp only [labels, List.filterMap_append, List.mem_append]
  exact Or.inl inside


local notation "TS" => TagState (n := n) (source := source) (P := P) (KemSK := KemSK)

private theorem wrap_grow {α : Type} (work : OracleComp (TagSpec (n := n) (source := source) (KemSK := KemSK)) α) (s : TS) (y)
    (hy : y ∈ support ((simulateQ wrap work).run s)) : ∃ suffix, y.2.1.2.2 = s.1.2.2 ++ suffix := by
  refine OracleComp.simulateQ_run_preserves_inv_of_query wrap (fun t : TS => ∃ suffix, t.1.2.2 = s.1.2.2 ++ suffix) ?_ work s
    ⟨[], by simp⟩ y hy
  rintro q t ⟨suffix, before⟩ z hz
  obtain ⟨more, appended, -⟩ := RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report_appended setup checks ambient
    selected pairs publicKey challenge selectedAccept q t z hz
  exact ⟨suffix ++ more, by rw [appended, before, List.append_assoc]⟩

private theorem word_grow (q : (VSpec RootT ObsT source KemSK).Domain) (s : TS) (y) (hy : y ∈ support ((W q).run s)) :
    ∃ suffix, y.2.1.2.2 = s.1.2.2 ++ suffix := by
  cases q with
  | view =>
    rw [view_run, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact wrap_grow setup checks ambient selected pairs publicKey challenge selectedAccept
      (simulateQ forget (lower created credential policy .view)) s z hz
  | low parsed query =>
    rw [low_run, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨more, appended, -⟩ := RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report_appended setup checks ambient
      selected pairs publicKey challenge selectedAccept (.inl (.inl (parsed, query))) s z hz
    exact ⟨more, appended⟩
  | read transcript request =>
    exact wrap_grow setup checks ambient selected pairs publicKey challenge selectedAccept
      (simulateQ forget (lower created credential policy (.read transcript request))) s y hy
  | kem handle =>
    exact wrap_grow setup checks ambient selected pairs publicKey challenge selectedAccept
      (simulateQ forget (lower created credential policy (.kem handle))) s y hy

private theorem word_logged (q : (VSpec RootT ObsT source KemSK).Domain) (s : TS) (held : Logged s) (y)
    (hy : y ∈ support ((W q).run s)) : Logged y.2 := by
  cases q with
  | view =>
    rw [view_run, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_logged setup checks ambient selected pairs publicKey
      challenge selectedAccept (simulateQ forget (lower created credential policy .view)) s held z hz
  | low parsed query =>
    rw [low_run, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tag_logged setup checks ambient selected pairs publicKey
      challenge selectedAccept (.inl (.inl (parsed, query))) s held z hz).2
  | read transcript request =>
    exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_logged setup checks
      ambient selected pairs publicKey challenge selectedAccept
      (simulateQ forget (lower created credential policy (.read transcript request))) s held y hy
  | kem handle =>
    exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_logged setup checks
      ambient selected pairs publicKey challenge selectedAccept
      (simulateQ forget (lower created credential policy (.kem handle))) s held y hy

private theorem low_inv (currentScope : Option Scope) (query : Low.Domain) (z : StateG RootT source KemSK × TS)
    (hz : TagInv z) : ∀ y ∈ support ((stack (lowG lastOf currentScope) W query).run z), TagInv y.2 := by
  obtain ⟨sc, sw⟩ := z
  intro y hy
  rw [stack_apply, support_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have unfolded : (lowG (source := source) (KemSK := KemSK) lastOf currentScope query).run sc = (do
      let view ← (VSpec RootT ObsT source KemSK).query .view
      let result ← (VSpec RootT ObsT source KemSK).query (.low view.parsed query)
      pure (result.1, afterLowG lastOf currentScope query result.1 result.2 view sc)) := rfl
  rw [unfolded] at hx
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  have loggedA := word_logged setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy
    .view sw hz.1 a ha
  have loggedB := word_logged setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy
    (.low a.1.parsed query) a.2 loggedA b hb
  have growA := labels_grow (word_grow setup checks ambient selected pairs publicKey challenge selectedAccept created credential
    policy .view sw a ha)
  have growB := labels_grow (word_grow setup checks ambient selected pairs publicKey challenge selectedAccept created credential
    policy (.low a.1.parsed query) a.2 b hb)
  have oldIn : ∀ m ∈ labels sw.1.2.2, m ∈ labels b.2.1.2.2 := fun m inside => growB m (growA m inside)
  refine ⟨loggedB, ?_, ?_⟩
  · intro owner info found m tagged
    rcases update_tags query b.1.1 (lastOf b.1.2) a.1.tokens sc.roots owner info found with old | ⟨handle, token⟩ | last
    · exact oldIn m (hz.2.1 owner info old m tagged)
    · rw [view_run, support_map] at ha
      obtain ⟨v, hv, rfl⟩ := ha
      simp only [tagView, Option.map_eq_some_iff] at token
      obtain ⟨root, -, same⟩ := token
      rw [← same] at tagged
      exact growB m (loggedA handle m tagged)
    · rw [lastOf_tag _ _ last] at tagged
      obtain ⟨bytes, reported⟩ := lastTag_mem _ m tagged
      rw [low_run, support_map] at hb
      obtain ⟨v, hv, rfl⟩ := hb
      exact (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tag_logged setup checks ambient selected pairs publicKey
        challenge selectedAccept (.inl (.inl (a.1.parsed, query))) a.2 loggedA v hv).1 bytes m reported
  · intro snapshot inside info found m tagged
    rcases note_tags currentScope query _ _ sc.roots sc.snapshots snapshot inside with old | ⟨owner, origin⟩
    · exact oldIn m (hz.2.2 snapshot old info found m tagged)
    · rw [found] at origin
      exact oldIn m (hz.2.1 owner info origin.symm m tagged)

private theorem query_inv (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat)
    (t : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (z : StateG RootT source KemSK × TS) (hz : TagInv z) :
    ∀ y ∈ support ((taggedStack setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy
      crypto serverKid bounds refused t).run z), TagInv y.2 := by
  obtain ⟨sc, sw⟩ := z
  intro y hy
  unfold taggedStack at hy
  rw [stack_apply, support_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  cases t with
  | inl query =>
    have unfolded : (ledgerG (source := source) (KemSK := KemSK) lastOf crypto serverKid bounds refused (.inl query)).run sc =
        (simulateQ (lowG lastOf (scopeG query sc))
          (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run
            sc.ledger)).run sc >>= fun result => pure (result.1.1, { result.2 with ledger := result.1.2 }) := rfl
    rw [unfolded, simulateQ_bind, StateT.run_bind, stack_run] at hx
    simp only [simulateQ_pure, StateT.run_pure, bind_map_left, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    have kept := OracleComp.simulateQ_run_preserves_inv_of_query (stack (lowG lastOf (scopeG query sc)) W) TagInv
      (low_inv setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy (scopeG query sc))
      _ (sc, sw) hz u hu
    exact ⟨kept.1, kept.2.1, kept.2.2⟩
  | inr request =>
    have reached : x.1 ∈ support ((readG (ObsT := ObsT) refused request).run sc) := by
      apply OracleComp.support_simulateQ_run'_subset W _ sw
      rw [StateT.run'_eq, support_map]
      exact ⟨x, hx, rfl⟩
    obtain ⟨roots, snapshots⟩ := read_keeps refused request sc x.1 reached
    have logged := OracleComp.simulateQ_run_preserves_inv_of_query W Logged
      (fun q s held y hy => word_logged setup checks ambient selected pairs publicKey challenge selectedAccept created credential
        policy q s held y hy) _ sw hz.1 x hx
    have grow := OracleComp.simulateQ_run_preserves_inv_of_query W (fun t : TS => ∃ suffix, t.1.2.2 = sw.1.2.2 ++ suffix)
      (by
        rintro q t ⟨suffix, before⟩ v hv
        obtain ⟨more, appended⟩ := word_grow setup checks ambient selected pairs publicKey challenge selectedAccept created
          credential policy q t v hv
        exact ⟨suffix ++ more, by rw [appended, before, List.append_assoc]⟩) _ sw ⟨[], by simp⟩ x hx
    refine ⟨logged, ?_⟩
    have held := tags_mono sc hz.2 (labels_grow grow)
    exact ⟨fun owner info found => held.1 owner info (by rw [← roots]; exact found),
      fun snapshot inside => held.2 snapshot (by rw [← snapshots]; exact inside)⟩

/-- The tag invariant holds along every supported run of the tagged stack. -/
theorem run_inv (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) {α : Type}
    (oa : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) α)
    (z : StateG RootT source KemSK × TS) (hz : TagInv z) :
    ∀ y ∈ support ((simulateQ (taggedStack setup checks ambient selected pairs publicKey challenge selectedAccept created credential
      policy crypto serverKid bounds refused) oa).run z), TagInv y.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query _ TagInv
    (query_inv setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy crypto serverKid
      bounds refused) oa z hz

/-- The initial tagged client state: empty ledger, no roots, no snapshots, empty history, flag down. -/
def initialT : StateG RootT source KemSK := ⟨RegistrationNativeLedger.empty, fun _ => none, [], ⟨0, []⟩, false⟩

/-- The tag invariant holds at the start of every tagged run. -/
theorem initial_inv (word : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := source)
    (P := P) (KemSK := KemSK)) : TagInv (initialT (source := source) (KemSK := KemSK), (word, fun _ => none)) :=
  ⟨fun _ _ none_some => by simp at none_some, fun _ _ none_some => by simp [initialT] at none_some,
    fun _ inside => by simp [initialT] at inside⟩

#guard_full_output_values word_erase includes [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_erase,
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.erase]
#guard_full_output_values stack_erase includes [stack_realize, ledger_realize, word_erase]
#guard_full_output_values word_tracks includes [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_log,
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.query_log]
#guard_full_output_values stack_tracks includes [program_tracks, word_tracks]
#guard_full_output_values run_inv includes [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tag_logged,
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.program_logged,
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report_appended, update_tags, note_tags, read_keeps]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.word_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.word_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.taggedStack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.taggedStack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.stack_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.stack_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.word_tracks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.word_tracks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.stack_tracks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.stack_tracks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.TagsIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.TagsIn

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.TagInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.TagInv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.run_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.run_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.initialT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.initialT

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.initial_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.initial_inv
