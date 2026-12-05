-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient
/-! Server case of the tested-root coverage law `TagCover`, part 2 (generic layer): the tag-reporting wrapper and the tagged Word service over an arbitrary Word service, and their erasure and transport laws.

The tag-reporting wrapper of `LiveFsRootIndexTagWord` and the tagged Word service of `LiveFsRootIndexTagClientStack` are built over the indexed Expand Word service. Here they are restated over an arbitrary Word service `S` in any monad, with a projection `trace` of its state to the WordRead trace (`wrapperP`, `wordTG`); the original objects are the generic ones at the indexed Expand Word service with `trace := (·.2.2)`, by definition (`wrapper_generic`, `wordT_generic`).

The erasure laws of the original objects hold for every Word service: forgetting reports and token tags gives back the service per query and per program (`eraseG`, `program_eraseG`), the tagged Word service erases to the lowered byte service (`word_eraseG`), the whole tagged stack erases to the generic byte stack (`stack_eraseG`), and the literal stack of `clientLedger` over the service is the projection of the tagged stack (`literal_projectionG`). Over an oracle base monad, a report is exactly the appended trace suffix whenever the service only appends to its trace (`report_appendedG`), and the token table changes only by `tokenUpdate` (`tag_stepG`). Finally, a state projection `π` along which one service erases to another (`Prod.map id π <$> (S' q).run s' = (S q).run (π s')`), with `trace' = trace ∘ π`, transports the wrapper, every program over it, the tagged Word service and every client stack over it (`wrapper_transport`, `program_transport`, `word_transport`, `stack_transport`). The names carry a `G` suffix where they restate an F-WP24a2/F-WP24a3 law, so that they never clash with those names when their namespaces are opened. -/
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

section GenericP
variable {n : Nat} {KemSK P : Type} {source : RegistrationNativeMldsa.Source}
variable {σ : Type} {m : Type → Type} [Monad m]

/-- The tag-reporting wrapper over an arbitrary Word service (trace entries over the actual native type). -/
noncomputable def wrapperP (S : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (StateT σ m))
    (trace : σ → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK)) :
    QueryImpl (TagSpec (n := n) (source := source) (KemSK := KemSK)) (StateT (σ × (Nat → Option Message)) m) := fun query s =>
  (fun z => ((z.1, report (trace s.1) (trace z.2)), (z.2, tokenUpdate query z.1 (report (trace s.1) (trace z.2)) s.2))) <$>
    (S query).run s.1

/-- The tagged Word service over the generic wrapper (the shape of `LiveFsRootIndexTagClientStack.wordT`). -/
noncomputable def wordTG (S : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (StateT σ m))
    (trace : σ → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source) :
    QueryImpl (VSpec RootT ObsT source KemSK) (StateT (σ × (Nat → Option Message)) m)
  | .view => fun s => (fun z => (tagView z.2.2 z.1, z.2)) <$>
      (simulateQ (wrapperP S trace) (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.forget (n := n) (source := source) (KemSK := KemSK))
        (lower created credential policy .view))).run s
  | .low parsed query => fun s => (fun z => ((z.1.1.1, (z.1.1.2, z.1.2)), z.2)) <$> (wrapperP S trace (.inl (.inl (parsed, query)))).run s
  | .read transcript request => simulateQ (wrapperP S trace) (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.forget (n := n) (source := source) (KemSK := KemSK))
      (lower created credential policy (.read transcript request)))
  | .kem handle => simulateQ (wrapperP S trace) (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.forget (n := n) (source := source) (KemSK := KemSK))
      (lower created credential policy (.kem handle)))

end GenericP

section Identity
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)

/-- The F-WP24a2 wrapper is the generic wrapper over the indexed Expand Word service. -/
theorem wrapper_generic :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.wrapper setup checks ambient selected pairs publicKey challenge selectedAccept =
      wrapperP (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected pairs publicKey
        challenge selectedAccept) (fun s => s.2.2) := rfl

/-- The F-WP24a3 tagged Word service is the generic one over the indexed Expand Word service. -/
theorem wordT_generic :
    wordT setup checks ambient selected pairs publicKey challenge selectedAccept created credential policy =
      wordTG (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected pairs publicKey
        challenge selectedAccept) (fun s => s.2.2) created credential policy := by
  funext query
  cases query <;> rfl

end Identity

/-! ### Generic erasure laws -/

section GenericLaws
variable {n : Nat} {KemSK P Value : Type} {source : RegistrationNativeMldsa.Source}
variable {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
variable (S : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (StateT σ m))
variable (trace : σ → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)

local notation "forgetT" => RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.forget (n := n) (source := source) (KemSK := KemSK)

omit [LawfulMonad m] in
private theorem wrapperP_run (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain) (s : σ × (Nat → Option Message)) :
    (wrapperP S trace query).run s =
      (fun z => ((z.1, report (trace s.1) (trace z.2)), (z.2, tokenUpdate query z.1 (report (trace s.1) (trace z.2)) s.2))) <$>
        (S query).run s.1 := rfl

/-- Forgetting the report and the token tags recovers the Word callback exactly. -/
theorem eraseG (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain) (s : σ × (Nat → Option Message)) :
    (fun z => (z.1.1, z.2.1)) <$> (wrapperP S trace query).run s = (S query).run s.1 := by
  rw [wrapperP_run, Functor.map_map]
  exact id_map _

/-- Forgetting reports and tags recovers every adaptive template program with its full Word state. -/
theorem program_eraseG (work : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Value) (s : σ × (Nat → Option Message)) :
    Prod.map id Prod.fst <$> (simulateQ (wrapperP S trace) (simulateQ forgetT work)).run s = (simulateQ S work).run s.1 := by
  induction work using OracleComp.inductionOn generalizing s with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.forget,
      StateT.run_bind, map_bind, bind_map_left]
    rw [← eraseG S trace query s, bind_map_left]
    exact bind_congr fun z => ih z.1.1 z.2

omit [LawfulMonad m] in
private theorem view_runG (s : σ × (Nat → Option Message)) :
    (wordTG S trace created credential policy .view).run s = (fun z : View RatchetChain × (σ × (Nat → Option Message)) =>
      (tagView z.2.2 z.1, z.2)) <$> (simulateQ (wrapperP S trace) (simulateQ forgetT (lower created credential policy .view))).run s := rfl

omit [LawfulMonad m] in
private theorem low_runG (parsed : Nat) (query : Low.Domain) (s : σ × (Nat → Option Message)) :
    (wordTG S trace created credential policy (.low parsed query)).run s =
      (fun z : ((Low.Range query × Obs) × Report) × (σ × (Nat → Option Message)) =>
        ((z.1.1.1, (z.1.1.2, z.1.2)), z.2)) <$> (wrapperP S trace (.inl (.inl (parsed, query)))).run s := rfl

/-- Per query, forgetting tags, reports and the token table recovers the lowered byte Word service. -/
theorem word_eraseG (query : (VSpec RatchetChain Obs source KemSK).Domain) (s : σ × (Nat → Option Message)) :
    Prod.map id Prod.fst <$> (simulateQ (wordTG S trace created credential policy) (tauT query)).run s =
      (simulateQ S (lower created credential policy query)).run s.1 := by
  cases query with
  | view =>
    simp only [tauT, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tauG, simulateQ_map, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_map, Functor.map_map]
    rw [← program_eraseG S trace (lower created credential policy .view) s]
    rw [view_runG, Functor.map_map]
    congr 1
    funext z
    simp [mapView_tag]
  | low parsed query =>
    simp only [tauT, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tauG, simulateQ_map, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_map, Functor.map_map, lower]
    rw [← eraseG S trace (.inl (.inl (parsed, query))) s]
    rw [low_runG, Functor.map_map]
    rfl
  | read transcript request =>
    simp only [tauT, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tauG, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact program_eraseG S trace _ s
  | kem handle =>
    simp only [tauT, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tauG, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact program_eraseG S trace _ s

/-- The whole tagged stack over the generic tagged Word service projects to the generic byte stack over the lowered service. -/
theorem stack_eraseG (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) {α : Type}
    (oa : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) α)
    (s : StateG RootT source KemSK) (x : σ × (Nat → Option Message)) :
    Prod.map id (Prod.map (projC Prod.fst) Prod.fst) <$>
        (simulateQ (stack (ledgerG lastOf crypto serverKid bounds refused) (wordTG S trace created credential policy)) oa).run (s, x) =
      (simulateQ (stack (ledgerG lastFixed crypto serverKid bounds refused)
        (fun q => simulateQ S (lower created credential policy q))) oa).run (projC Prod.fst s, x.1) :=
  stack_realize (ledgerG lastFixed crypto serverKid bounds refused) (ledgerG lastOf crypto serverKid bounds refused) tauT
    (projC Prod.fst) (fun t s => ledger_realize Prod.fst Prod.fst lastOf lastOf_compat crypto serverKid bounds refused t s)
    (fun q => simulateQ S (lower created credential policy q)) (wordTG S trace created credential policy) Prod.fst
    (word_eraseG S trace created credential policy) oa s x

/-- The literal stack of `clientLedger` over the Word service is, up to `proj1`, the projection of the tagged stack started at any tagged state that projects to the same generic state. -/
theorem literal_projectionG (crypto : Pqxdh.Crypto) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (refused : Option Nat) {α : Type}
    (oa : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) α)
    (s : ClientState n source KemSK) (sT : StateG RootT source KemSK) (agree : proj1 s = projC Prod.fst sT)
    (x : σ × (Nat → Option Message)) :
    Prod.map id (Prod.map proj1 id) <$> (simulateQ (stack (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger
        crypto created credential policy refused serverKid bounds) S) oa).run (s, x.1) =
      Prod.map id (Prod.map (projC Prod.fst) Prod.fst) <$>
        (simulateQ (stack (ledgerG lastOf crypto serverKid bounds refused) (wordTG S trace created credential policy)) oa).run (sT, x) := by
  rw [stack_eraseG, stack_lower_base _ (ledgerG lastFixed crypto serverKid bounds refused) (lower created credential policy) proj1
    (fun t s => ledger_source crypto created credential policy refused serverKid bounds t s), agree]

/-! ### Transport along a state projection of the Word service -/

variable {σ' : Type} (S' : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (StateT σ' m)) (π : σ' → σ)
variable (law : ∀ q s', Prod.map id π <$> (S' q).run s' = (S q).run (π s'))

include law in
/-- A state projection along which one Word service erases to another, with the matching trace, transports the wrapper per query. -/
theorem wrapper_transport (trace' : σ' → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (same : trace' = trace ∘ π) (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain) (s : σ' × (Nat → Option Message)) :
    Prod.map id (Prod.map π id) <$> (wrapperP S' trace' query).run s = (wrapperP S trace query).run (Prod.map π id s) := by
  subst same
  rw [wrapperP_run, wrapperP_run, Functor.map_map, Prod.map_fst, ← law query s.1, Functor.map_map]
  rfl

include law in
/-- The same transport for every program over the wrapper. -/
theorem program_transport (trace' : σ' → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (same : trace' = trace ∘ π) {α : Type} (work : OracleComp (TagSpec (n := n) (source := source) (KemSK := KemSK)) α)
    (s : σ' × (Nat → Option Message)) :
    Prod.map id (Prod.map π id) <$> (simulateQ (wrapperP S' trace') work).run s =
      (simulateQ (wrapperP S trace) work).run (Prod.map π id s) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq (wrapperP S' trace') (wrapperP S trace) (Prod.map π id)
    (wrapper_transport S trace S' π law trace' same) work s

include law in
/-- The transport of the tagged Word service per query. -/
theorem word_transport (trace' : σ' → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (same : trace' = trace ∘ π) (query : (VSpec RootT ObsT source KemSK).Domain) (s : σ' × (Nat → Option Message)) :
    Prod.map id (Prod.map π id) <$> (wordTG S' trace' created credential policy query).run s =
      (wordTG S trace created credential policy query).run (Prod.map π id s) := by
  cases query with
  | view =>
    rw [view_runG, view_runG, ← program_transport S trace S' π law trace' same, Functor.map_map, Functor.map_map]
    rfl
  | low parsed query =>
    rw [low_runG, low_runG, ← wrapper_transport S trace S' π law trace' same, Functor.map_map, Functor.map_map]
    rfl
  | read transcript request => exact program_transport S trace S' π law trace' same _ s
  | kem handle => exact program_transport S trace S' π law trace' same _ s

include law in
/-- Every client stack over the tagged Word service of `S'` projects, on the Word component, to the one over the tagged Word service of `S`. -/
theorem stack_transport (trace' : σ' → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (same : trace' = trace ∘ π) {ιA : Type} {A : OracleSpec ιA} {τ : Type}
    (client : QueryImpl A (StateT τ (OracleComp (VSpec RootT ObsT source KemSK)))) {α : Type} (oa : OracleComp A α)
    (c : τ) (s : σ' × (Nat → Option Message)) :
    Prod.map id (Prod.map id (Prod.map π id)) <$> (simulateQ (stack client (wordTG S' trace' created credential policy)) oa).run (c, s) =
      (simulateQ (stack client (wordTG S trace created credential policy)) oa).run (c, Prod.map π id s) := by
  have step : ∀ t (z : τ × (σ' × (Nat → Option Message))), Prod.map id (Prod.map id (Prod.map π id)) <$>
      (stack client (wordTG S' trace' created credential policy) t).run z =
        (stack client (wordTG S trace created credential policy) t).run (Prod.map id (Prod.map π id) z) := by
    intro t z
    obtain ⟨sc, sw⟩ := z
    rw [stack_apply, Prod.map_apply, id_eq, stack_apply,
      ← OracleComp.map_run_simulateQ_eq_of_query_map_eq (wordTG S' trace' created credential policy)
        (wordTG S trace created credential policy) (Prod.map π id) (word_transport S trace created credential policy S' π law trace' same)
        ((client t).run sc) sw, Functor.map_map, Functor.map_map]
    rfl
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq (stack client (wordTG S' trace' created credential policy))
    (stack client (wordTG S trace created credential policy)) (Prod.map id (Prod.map π id)) step oa (c, s)

end GenericLaws

/-! ### Support laws over an oracle base monad -/

section SupportLaws
variable {n : Nat} {KemSK P : Type} {source : RegistrationNativeMldsa.Source}
variable {σ ι' : Type} {spec' : OracleSpec ι'}
variable (S : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (StateT σ (OracleComp spec')))
variable (trace : σ → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))

/-- Provenance by callback occurrence: if the service only appends to its trace, the report is exactly the appended suffix. -/
theorem report_appendedG (appends : ∀ q (s : σ), ∀ z ∈ support ((S q).run s), ∃ suffix, trace z.2 = trace s ++ suffix)
    (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain) (s : σ × (Nat → Option Message))
    (z) (hz : z ∈ support ((wrapperP S trace query).run s)) :
    ∃ suffix, trace z.2.1 = trace s.1 ++ suffix ∧ z.1.2 = suffix.map fun entry => (entry.reply, coordinate entry) := by
  rw [wrapperP_run, support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨suffix, appended⟩ := appends query s.1 x hx
  refine ⟨suffix, appended, ?_⟩
  simp only [report, appended, List.drop_left]

/-- Each supported wrapper step updates the token-tag table from its own reply and report. -/
theorem tag_stepG (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain) (s : σ × (Nat → Option Message))
    (z) (hz : z ∈ support ((wrapperP S trace query).run s)) : z.2.2 = tokenUpdate query z.1.1 z.1.2 s.2 := by
  rw [wrapperP_run, support_map] at hz
  obtain ⟨x, -, rfl⟩ := hz
  rfl

end SupportLaws

#guard_full_output_values word_eraseG includes [program_eraseG, eraseG]
#guard_full_output_values stack_eraseG includes [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.stack_realize,
  RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.ledger_realize, word_eraseG]
#guard_full_output_values literal_projectionG includes [stack_eraseG, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.stack_lower_base,
  RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledger_source]
#guard_full_output_values stack_transport includes [word_transport, program_transport, wrapper_transport]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wrapperP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wrapperP

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wordTG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wordTG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wrapper_generic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wrapper_generic

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wordT_generic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wordT_generic

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.eraseG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.eraseG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.program_eraseG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.program_eraseG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.word_eraseG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.word_eraseG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.stack_eraseG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.stack_eraseG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.literal_projectionG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.literal_projectionG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wrapper_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wrapper_transport

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.program_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.program_transport

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.word_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.word_transport

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.stack_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.stack_transport

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.report_appendedG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.report_appendedG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.tag_stepG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.tag_stepG
