-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
import BeaconcryptCore.Computational.RegistrationNativeWorldViewEffects
import BeaconcryptCore.Computational.RegistrationNativeKemWorldEffects
/-! Per-leaf commutation framework for the archival route A' World client (A-FA-16b, core part).

The later-disclosure entry callbacks (`LaterDisclosureEntryCallbacks`, the Codex side) and their World-external mirror (`LaterDisclosureWorldInterpreter`, the joint side) are both built from leaf handlers on the same entry state `EntryCallbacksState.State`. On the Codex side a leaf runs in `OracleComp EntrySpec` and is answered by VCVio's lazy uniform 108-byte entry table (`PqxdhRegistrationJointKemSecondEntry.lazyImpl`, the uniform end of the root-derivation hybrid); the record World is the coordinate `world.world.1` of the entry state. On the joint side a leaf runs in `OracleComp (EnvEffects n)` and its effects are answered by the shared record World `PqxdhRecordLiftWorld.effects`, held separately. `codexRun` and `jointRun` flatten the two executions to `ProbComp` state transformers, on `State × EntryCache` and `State × World` respectively.

`joint` maps a joint state to the Codex state it corresponds to: the separately held World is put back into the entry state and the lazy entry cache is the entry table of the entry state. `maskJ` is the analysis projection under which the two sides agree: it forgets the private accounting coordinates of the record World (the uniform-draw counter, the native call map and the EnvEffects coin-effect ledger, i.e. `RegistrationNativeKemWorldUniform.mask ∘ RegistrationNativeWorldView.project`) and the record-request journal `Local.recordRequests`; no operational coordinate is forgotten. `Commutes j c` says that the joint computation `j` and the Codex computation `c` agree under `maskJ ∘ joint`, `Input c` says that the masked Codex outcome depends only on the masked input, and `KeepsPlaced j` says that `j` never writes the record World coordinate of the entry state.

The generic results are: the EnvEffects coins of a World-free computation, seen through the mask, are its plain coins (`coins_mask`); the lazy table answers a lifted coin computation without touching its cache (`lazy_lift`); World effects are input-congruent for the mask (`effects_input`); a World-free local computation (`OuterFree`) commutes, is input-congruent and keeps the placeholder (`local_commutes`, `local_input`, `local_placed`); per-query commutation and input congruence lift to the simulation of any program (`commute_simulate`, `input_simulate`), and the two flattened simulations are the flattening of the two nested ones (`codexRun_simulate`, `jointRun_simulate`); a commutation lifts through `LaterDisclosureWorldInterpreter.zoom` to the environment state (`commutes_zoom`, `placed_zoom`); the World-neutral read commutes unconditionally and a neutral write commutes when it keeps the entry table; and the neutral requests satisfy the get/put laws on both flattened sides. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal
open PqxdhServerAuthKeySchedule (Output)
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State Entries)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env EnvM EA worldOf withWorld placeholder eraseWorld
  liftLocal coins zoom embedN Placed GetPutLaws)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-! ## States and masks -/

/-- The shared record World (`PqxdhRecordLiftWorld.State`, `C/PqxdhRecordLiftWorld.lean:36`). -/
abbrev World (n : Nat) := PqxdhRecordLiftWorld.State n

/-- The cache of the lazy uniform entry table (`PqxdhRegistrationJointKemSecondEntry.lazyImpl`, `C/PqxdhRegistrationJointKemSecondEntryTable.lean:210`). -/
abbrev EntryCache := (PqxdhCorrelatedExtractFamily.Message →ₒ Output).QueryCache

/-- The analysis view of the record World: the uniform-draw counter (`RegistrationNativeKemWorldUniform.mask`), the native call map and the EnvEffects coin-effect ledger (`RegistrationNativeWorldView.project`) are forgotten; every operational coordinate is kept. -/
def maskW (w : World n) : World n := RegistrationNativeKemWorldUniform.mask (RegistrationNativeWorldView.project w)

/-- The analysis view of a Local World: the record World through `maskW`, and the write-only record-request journal cleared. -/
def maskLocal (l : RegistrationServerRootCompiler.Local n) : RegistrationServerRootCompiler.Local n :=
  { l with recordRequests := [], world := (maskW l.world.1, l.world.2) }

/-- The analysis view of an entry state (only the Local World changes). -/
def maskE (e : State n mlSource KemSK P) : State n mlSource KemSK P := { e with world := maskLocal e.world }

/-- The analysis view of a Codex state; the lazy entry cache is kept. -/
def maskJ (x : State n mlSource KemSK P × EntryCache) : State n mlSource KemSK P × EntryCache := (maskE x.1, x.2)

/-- The Codex state of a joint state: the separately held World put back into the entry state, and the entry table as the lazy entry cache. -/
def joint (s : State n mlSource KemSK P × World n) : State n mlSource KemSK P × EntryCache :=
  (withWorld s.1 s.2, OracleSpec.QueryCache.ofFn s.1.entries)

/-- An entry state is placed: its record World coordinate is the placeholder (the entry form of `LaterDisclosureWorldInterpreter.Placed`). -/
def EntryPlaced (e : State n mlSource KemSK P) : Prop := worldOf e = placeholder

/-! ## Flattened executions and the commutation predicates -/

/-- A Codex leaf computation under the lazy uniform entry table, flattened to a state transformer on entry state and cache. -/
noncomputable def codexRun {α : Type} (work : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α) :
    StateT (State n mlSource KemSK P × EntryCache) ProbComp α := fun x =>
  (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl (work.run x.1)).run x.2

/-- A World-external leaf computation run against the shared record World, flattened to a state transformer on entry state and World. -/
noncomputable def jointRun {α : Type} (work : StateT (State n mlSource KemSK P) (Env n) α) :
    StateT (State n mlSource KemSK P × World n) ProbComp α := fun s =>
  (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects (work.run s.1)).run s.2

/-- A Codex leaf handler under the lazy entry table. -/
noncomputable def codexOf {κ : Type} {Leaf : OracleSpec κ}
    (leaf : QueryImpl Leaf (StateT (State n mlSource KemSK P) (OracleComp EntrySpec))) :
    QueryImpl Leaf (StateT (State n mlSource KemSK P × EntryCache) ProbComp) := fun query => codexRun (leaf query)

/-- A World-external leaf handler against the shared record World. -/
noncomputable def jointOf {κ : Type} {Leaf : OracleSpec κ}
    (leaf : QueryImpl Leaf (StateT (State n mlSource KemSK P) (Env n))) :
    QueryImpl Leaf (StateT (State n mlSource KemSK P × World n) ProbComp) := fun query => jointRun (leaf query)

/-- Commutation of a joint computation with a Codex computation: from every joint state, the masked Codex image of the joint outcome is the masked Codex outcome from the Codex image of the joint state. -/
def Commutes {α : Type} (j : StateT (State n mlSource KemSK P) (Env n) α)
    (c : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α) : Prop :=
  ∀ s : State n mlSource KemSK P × World n,
    Prod.map id (maskJ ∘ joint) <$> (jointRun j).run s = Prod.map id maskJ <$> (codexRun c).run (joint s)

/-- Mask congruence of a Codex computation: the masked outcome depends only on the masked input. -/
def Input {α : Type} (c : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α) : Prop :=
  ∀ x : State n mlSource KemSK P × EntryCache,
    Prod.map id maskJ <$> (codexRun c).run (maskJ x) = Prod.map id maskJ <$> (codexRun c).run x

/-- A joint computation keeps the placeholder in the record World coordinate on every reached outcome. -/
def KeepsPlaced {α : Type} (j : StateT (State n mlSource KemSK P) (Env n) α) : Prop :=
  ∀ s : State n mlSource KemSK P × World n, EntryPlaced s.1 →
    ∀ r ∈ support ((jointRun j).run s), EntryPlaced r.2.1

/-! ## Run equations -/

theorem codexRun_run {α : Type} (work : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α)
    (x : State n mlSource KemSK P × EntryCache) :
    (codexRun work).run x =
      (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl (work.run x.1)).run x.2 := rfl

theorem jointRun_run {α : Type} (work : StateT (State n mlSource KemSK P) (Env n) α) (s : State n mlSource KemSK P × World n) :
    (jointRun work).run s = (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects (work.run s.1)).run s.2 := rfl

/-! ## Mask algebra -/

theorem maskW_idem (w : World n) : maskW (maskW w) = maskW w := by
  simp only [maskW, RegistrationNativeKemWorldUniform.mask, RegistrationNativeWorldView.project,
    RegistrationNativeWorldView.eraseNative, RegistrationWorldCoinCompiler.eraseCoin, Function.update_idem]

theorem maskJ_idem (x : State n mlSource KemSK P × EntryCache) : maskJ (maskJ x) = maskJ x := by
  simp only [maskJ, maskE, maskLocal, maskW_idem]

/-- The masked entry state does not depend on the private accounting of its record World. -/
theorem maskE_withWorld (e : State n mlSource KemSK P) (w : World n) : maskE (withWorld e (maskW w)) = maskE (withWorld e w) := by
  simp only [maskE, maskLocal, withWorld, maskW_idem]

/-- The Codex image of a joint state, seen through the mask, does not depend on the private accounting of the World. -/
theorem maskJ_joint (e : State n mlSource KemSK P) (w : World n) : maskJ (joint (e, maskW w)) = maskJ (joint (e, w)) := by
  simp only [maskJ, joint, maskE_withWorld]

private theorem map_maskW {β : Type} (work : ProbComp (β × World n)) :
    Prod.map id maskW <$> work =
      Prod.map id RegistrationNativeKemWorldUniform.mask <$> (Prod.map id RegistrationNativeWorldView.project <$> work) := by
  rw [Functor.map_map]
  rfl

private theorem map_swap {β : Type} (work : ProbComp (β × World n)) :
    Prod.map id RegistrationNativeKemWorldUniform.mask <$> (Prod.map id RegistrationNativeWorldView.project <$> work) =
      Prod.map id RegistrationNativeWorldView.project <$> (Prod.map id RegistrationNativeKemWorldUniform.mask <$> work) := by
  rw [Functor.map_map, Functor.map_map]
  rfl

/-! ## World effects, coins and the lazy table -/

/-- Every World effect is input-congruent for the analysis view (`RegistrationNativeKemWorldEffects.effects_input`, `RegistrationNativeWorldViewEffects.effects_input`). -/
theorem effects_input (query : (EnvEffects n).Domain) (w : World n) :
    Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects query).run w =
      Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects query).run (maskW w) := by
  calc Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects query).run w
      = Prod.map id RegistrationNativeKemWorldUniform.mask <$> (Prod.map id RegistrationNativeWorldView.project <$>
          (PqxdhRecordLiftWorld.effects query).run w) := map_maskW _
    _ = Prod.map id RegistrationNativeKemWorldUniform.mask <$> (Prod.map id RegistrationNativeWorldView.project <$>
          (PqxdhRecordLiftWorld.effects query).run (RegistrationNativeWorldView.project w)) := by
        rw [RegistrationNativeWorldViewEffects.effects_input query w]
    _ = Prod.map id RegistrationNativeWorldView.project <$> (Prod.map id RegistrationNativeKemWorldUniform.mask <$>
          (PqxdhRecordLiftWorld.effects query).run (RegistrationNativeWorldView.project w)) := map_swap _
    _ = Prod.map id RegistrationNativeWorldView.project <$> (Prod.map id RegistrationNativeKemWorldUniform.mask <$>
          (PqxdhRecordLiftWorld.effects query).run (maskW w)) := by
        rw [RegistrationNativeKemWorldEffects.effects_input query (RegistrationNativeWorldView.project w)]
        rfl
    _ = Prod.map id RegistrationNativeKemWorldUniform.mask <$> (Prod.map id RegistrationNativeWorldView.project <$>
          (PqxdhRecordLiftWorld.effects query).run (maskW w)) := (map_swap _).symm
    _ = Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects query).run (maskW w) := (map_maskW _).symm

/-- EnvEffects coins of a World-free computation, seen through the analysis view, are its plain coins with the masked World. -/
theorem coins_mask {α : Type} (work : ProbComp α) (w : World n) :
    Prod.map id maskW <$> (simulateQ PqxdhRecordLiftWorld.effects (coins (n := n) work)).run w =
      (fun value => (value, maskW w)) <$> work := by
  rw [map_maskW]
  exact (congrArg (fun distribution => Prod.map id RegistrationNativeKemWorldUniform.mask <$> distribution)
    (RegistrationNativeWorldView.coins work w)).trans
      (RegistrationNativeKemWorldUniform.sampled_mask work (RegistrationNativeWorldView.project w))

/-- The lazy uniform entry table answers a lifted coin computation with its plain coins and an unchanged cache. -/
theorem lazy_lift {α : Type} (work : ProbComp α) (cache : EntryCache) :
    (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl (OracleComp.liftComp work EntrySpec)).run cache =
      (fun value => (value, cache)) <$> work := by
  unfold PqxdhRegistrationJointKemSecondEntry.lazyImpl
  rw [QueryImpl.simulateQ_add_liftComp_left]
  simp

/-- Support of an EnvEffects coin computation projects to the support of its plain coins. -/
theorem coins_support {α : Type} (work : ProbComp α) (w : World n) (r : α × World n)
    (reached : r ∈ support ((simulateQ PqxdhRecordLiftWorld.effects (coins (n := n) work)).run w)) :
    r.1 ∈ support work := by
  have mapped : Prod.map id maskW r ∈ support (Prod.map id maskW <$>
      (simulateQ PqxdhRecordLiftWorld.effects (coins (n := n) work)).run w) := by
    rw [support_map]
    exact ⟨r, reached, rfl⟩
  rw [coins_mask, support_map] at mapped
  obtain ⟨value, sampled, same⟩ := mapped
  have first := congrArg Prod.fst same
  simp only [Prod.map_fst, id_eq] at first
  exact first ▸ sampled

/-! ## Local World-free computations -/

/-- The coordinates of an entry state that no World-free leaf reads or writes: the record World, the record-request journal and the entry table. -/
abbrev Outer (n : Nat) := World n × List RegistrationWorldAgreement.RecordCall × Entries

/-- The outer coordinates of an entry state. -/
def outerOf (e : State n mlSource KemSK P) : Outer n := (e.world.world.1, e.world.recordRequests, e.entries)

/-- Replace the outer coordinates of an entry state. -/
def withOuter (e : State n mlSource KemSK P) (o : Outer n) : State n mlSource KemSK P :=
  { e with world := { e.world with world := (o.1, e.world.world.2), recordRequests := o.2.1 }, entries := o.2.2 }

/-- A World-free stateful coin computation on the entry state: it neither reads nor writes the outer coordinates. -/
def OuterFree {α : Type} (work : StateT (State n mlSource KemSK P) ProbComp α) : Prop :=
  ∀ e o, work.run (withOuter e o) = (fun r => (r.1, withOuter r.2 o)) <$> work.run e

/-- The masked entry state forgets the record-request journal and the private World accounting. -/
theorem maskE_withOuter (e : State n mlSource KemSK P) (w : World n) (requests requests' : List RegistrationWorldAgreement.RecordCall)
    (entries : Entries) : maskE (withOuter e (maskW w, requests, entries)) = maskE (withOuter e (w, requests', entries)) := by
  simp only [maskE, maskLocal, withOuter, maskW_idem]

/-- The Codex form of a World-free computation: its coins are lifted into the entry oracle. -/
noncomputable def codexLocal {α : Type} (work : StateT (State n mlSource KemSK P) ProbComp α) :
    StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α := fun e => OracleComp.liftComp (work.run e) EntrySpec

theorem codexLocal_run {α : Type} (work : StateT (State n mlSource KemSK P) ProbComp α) (e : State n mlSource KemSK P) :
    (codexLocal work).run e = OracleComp.liftComp (work.run e) EntrySpec := rfl

private theorem liftLocal_run {α : Type} (work : StateT (State n mlSource KemSK P) ProbComp α) (e : State n mlSource KemSK P) :
    (liftLocal (n := n) work).run e = coins (work.run e) := rfl

private theorem outer_self {α : Type} (work : StateT (State n mlSource KemSK P) ProbComp α) (free : OuterFree work)
    (e : State n mlSource KemSK P) :
    work.run e = (fun r => (r.1, withOuter r.2 (outerOf e))) <$> work.run e := free e (outerOf e)

/-- A World-free computation with EnvEffects coins, run against the World, is its plain run with the masked World. -/
private theorem local_joint {α : Type} (work : StateT (State n mlSource KemSK P) ProbComp α) (e : State n mlSource KemSK P)
    (w : World n) :
    Prod.map id (maskJ ∘ joint) <$> (jointRun (liftLocal (n := n) work)).run (e, w) =
      (fun v => (v.1, maskJ (joint (v.2, w)))) <$> work.run e := by
  rw [jointRun_run, liftLocal_run, Functor.map_map]
  calc (Prod.map id (maskJ ∘ joint) ∘ fun r => (r.1.1, (r.1.2, r.2))) <$>
        (simulateQ PqxdhRecordLiftWorld.effects (coins (n := n) (work.run e))).run w
      = (fun r => (r.1.1, maskJ (joint (r.1.2, r.2)))) <$> (Prod.map id maskW <$>
          (simulateQ PqxdhRecordLiftWorld.effects (coins (n := n) (work.run e))).run w) := by
        rw [Functor.map_map]
        congr 1
        funext r
        exact congrArg (Prod.mk r.1.1) (maskJ_joint r.1.2 r.2).symm
    _ = (fun v => (v.1, maskJ (joint (v.2, w)))) <$> work.run e := by
        rw [coins_mask, Functor.map_map]
        congr 1
        funext v
        exact congrArg (Prod.mk v.1) (maskJ_joint v.2 w)

theorem local_commutes {α : Type} (work : StateT (State n mlSource KemSK P) ProbComp α) (free : OuterFree work) :
    Commutes (liftLocal (n := n) work) (codexLocal work) := by
  rintro ⟨e, w⟩
  rw [local_joint, codexRun_run, codexLocal_run, lazy_lift, Functor.map_map, Functor.map_map]
  change _ = _ <$> work.run (withOuter e (w, e.world.recordRequests, e.entries))
  rw [free, outer_self work free e, Functor.map_map, Functor.map_map, Functor.map_map]
  rfl

theorem local_input {α : Type} (work : StateT (State n mlSource KemSK P) ProbComp α) (free : OuterFree work) :
    Input (codexLocal (n := n) work) := by
  rintro ⟨e, cache⟩
  rw [codexRun_run, codexRun_run, codexLocal_run, codexLocal_run, lazy_lift, lazy_lift, Functor.map_map,
    Functor.map_map, Functor.map_map, Functor.map_map]
  change _ <$> work.run (withOuter e (maskW e.world.world.1, [], e.entries)) = _
  rw [free, outer_self work free e, Functor.map_map, Functor.map_map, Functor.map_map]
  congr 1
  funext v
  change (v.1, (maskE (withOuter (withOuter v.2 (outerOf e)) (maskW e.world.world.1, [], e.entries)), cache)) =
    (v.1, (maskE (withOuter v.2 (outerOf e)), cache))
  rw [maskE_withOuter]
  rfl

theorem local_placed {α : Type} (work : StateT (State n mlSource KemSK P) ProbComp α) (free : OuterFree work) :
    KeepsPlaced (liftLocal (n := n) work) := by
  rintro ⟨e, w⟩ placed r reached
  rw [jointRun_run, liftLocal_run, support_map] at reached
  obtain ⟨inner, innerReached, rfl⟩ := reached
  have sampled := coins_support (n := n) (work.run e) w inner innerReached
  rw [outer_self work free e, support_map] at sampled
  obtain ⟨v, _, same⟩ := sampled
  change EntryPlaced inner.1.2
  rw [← same]
  exact placed

/-! ## Programs: simulation and flattening -/

/-- Per-query commutation and input congruence lift to the simulation of any program. -/
theorem commute_simulate {κ α Sj Sc : Type} {spec : OracleSpec κ}
    (hj : QueryImpl spec (StateT Sj ProbComp)) (hc : QueryImpl spec (StateT Sc ProbComp))
    (rel : Sj → Sc) (mask : Sc → Sc)
    (commute : ∀ query s, Prod.map id (mask ∘ rel) <$> (hj query).run s = Prod.map id mask <$> (hc query).run (rel s))
    (input : ∀ query x, Prod.map id mask <$> (hc query).run (mask x) = Prod.map id mask <$> (hc query).run x)
    (work : OracleComp spec α) (s : Sj) :
    Prod.map id (mask ∘ rel) <$> (simulateQ hj work).run s = Prod.map id mask <$> (simulateQ hc work).run (rel s) := by
  let masked : QueryImpl spec (StateT Sc ProbComp) := fun query => StateT.mk fun x => Prod.map id mask <$> (hc query).run x
  have codex := OracleComp.map_run_simulateQ_eq_of_query_map_eq hc masked mask
    (fun query x => (input query x).symm) work (rel s)
  have joined := OracleComp.map_run_simulateQ_eq_of_query_map_eq hj masked (mask ∘ rel)
    (fun query s => by
      change _ = Prod.map id mask <$> (hc query).run (mask (rel s))
      rw [input, commute]) work s
  rw [joined, codex]
  rfl

theorem input_simulate {κ α Sc : Type} {spec : OracleSpec κ} (hc : QueryImpl spec (StateT Sc ProbComp)) (mask : Sc → Sc)
    (idem : ∀ x, mask (mask x) = mask x)
    (input : ∀ query x, Prod.map id mask <$> (hc query).run (mask x) = Prod.map id mask <$> (hc query).run x)
    (work : OracleComp spec α) (x : Sc) :
    Prod.map id mask <$> (simulateQ hc work).run (mask x) = Prod.map id mask <$> (simulateQ hc work).run x := by
  let masked : QueryImpl spec (StateT Sc ProbComp) := fun query => StateT.mk fun x => Prod.map id mask <$> (hc query).run x
  have codex := fun start => OracleComp.map_run_simulateQ_eq_of_query_map_eq hc masked mask
    (fun query x => (input query x).symm) work start
  rw [codex, codex, idem]

/-- Flattening of a nested simulation: an inner state transformer interpreted by a stateful outer handler is the simulation by the flattened leaves. -/
theorem flatten_simulate {κ κ' α S σ : Type} {spec : OracleSpec κ} {outerSpec : OracleSpec κ'}
    (outer : QueryImpl outerSpec (StateT σ ProbComp)) (inner : QueryImpl spec (StateT S (OracleComp outerSpec)))
    (work : OracleComp spec α) (s : S) (t : σ) :
    (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ outer ((simulateQ inner work).run s)).run t =
      (simulateQ (fun query => (StateT.mk fun (x : S × σ) =>
        (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ outer ((inner query).run x.1)).run x.2 :
          StateT (S × σ) ProbComp _)) work).run (s, t) := by
  induction work using OracleComp.inductionOn generalizing s t with
  | pure value => simp
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, map_bind, StateT.run_mk, bind_map_left]
      congr 1
      funext r
      exact ih r.1.1 r.1.2 r.2

theorem codexRun_simulate {κ α : Type} {Leaf : OracleSpec κ}
    (leaf : QueryImpl Leaf (StateT (State n mlSource KemSK P) (OracleComp EntrySpec))) (work : OracleComp Leaf α) :
    codexRun (simulateQ leaf work) = simulateQ (codexOf leaf) work := by
  funext x
  exact flatten_simulate PqxdhRegistrationJointKemSecondEntry.lazyImpl leaf work x.1 x.2

theorem jointRun_simulate {κ α : Type} {Leaf : OracleSpec κ}
    (leaf : QueryImpl Leaf (StateT (State n mlSource KemSK P) (Env n))) (work : OracleComp Leaf α) :
    jointRun (simulateQ leaf work) = simulateQ (jointOf leaf) work := by
  funext s
  exact flatten_simulate PqxdhRecordLiftWorld.effects leaf work s.1 s.2

/-- A program whose every leaf commutes and is input-congruent commutes as a whole. -/
theorem simulate_commutes {κ α : Type} {Leaf : OracleSpec κ}
    (hj : QueryImpl Leaf (StateT (State n mlSource KemSK P) (Env n)))
    (hc : QueryImpl Leaf (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (commute : ∀ query, Commutes (hj query) (hc query)) (input : ∀ query, Input (hc query)) (work : OracleComp Leaf α) :
    Commutes (simulateQ hj work) (simulateQ hc work) := by
  intro s
  rw [codexRun_simulate, jointRun_simulate]
  exact commute_simulate (jointOf hj) (codexOf hc) joint maskJ (fun query => commute query) (fun query => input query) work s

/-- A program whose every leaf is input-congruent is input-congruent as a whole. -/
theorem simulate_input {κ α : Type} {Leaf : OracleSpec κ}
    (hc : QueryImpl Leaf (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (input : ∀ query, Input (hc query)) (work : OracleComp Leaf α) : Input (simulateQ hc work) := by
  intro x
  rw [codexRun_simulate]
  exact input_simulate (codexOf hc) maskJ maskJ_idem (fun query => input query) work x

/-- Leafwise placement gives placement of every simulated program. -/
theorem simulate_placed {κ α : Type} {Leaf : OracleSpec κ}
    (hj : QueryImpl Leaf (StateT (State n mlSource KemSK P) (Env n)))
    (placed : ∀ query, KeepsPlaced (hj query)) (work : OracleComp Leaf α) : KeepsPlaced (simulateQ hj work) := by
  intro s start r reached
  rw [jointRun_simulate] at reached
  induction work using OracleComp.inductionOn generalizing s r with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst reached
      exact start
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind] at reached
      rw [support_bind] at reached
      simp only [Set.mem_iUnion] at reached
      obtain ⟨middle, middleReached, rest⟩ := reached
      exact ih middle.1 middle.2 (placed query s start middle middleReached) r rest

/-- The three per-leaf obligations together: commutation, Codex input congruence and placement. -/
structure Step {α : Type} (j : StateT (State n mlSource KemSK P) (Env n) α)
    (c : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α) : Prop where
  commutes : Commutes j c
  input : Input c
  placed : KeepsPlaced j

/-- A World-free local leaf satisfies all three obligations. -/
theorem local_step {α : Type} (work : StateT (State n mlSource KemSK P) ProbComp α) (free : OuterFree work) :
    Step (liftLocal (n := n) work) (codexLocal work) :=
  ⟨local_commutes work free, local_input work free, local_placed work free⟩

/-- Leafwise steps give the step of every simulated program. -/
theorem simulate_step {κ α : Type} {Leaf : OracleSpec κ}
    (hj : QueryImpl Leaf (StateT (State n mlSource KemSK P) (Env n)))
    (hc : QueryImpl Leaf (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (steps : ∀ query, Step (hj query) (hc query)) (work : OracleComp Leaf α) :
    Step (simulateQ hj work) (simulateQ hc work) :=
  ⟨simulate_commutes hj hc (fun query => (steps query).commutes) (fun query => (steps query).input) work,
    simulate_input hc (fun query => (steps query).input) work,
    simulate_placed hj (fun query => (steps query).placed) work⟩

/-! ## Environment state -/

/-- The joint state of the environment: environment state and shared World. -/
abbrev JointA (n : Nat) (mlSource : RegistrationNativeMldsa.Source) (KemSK P : Type) := EA n mlSource KemSK P × World n

/-- The Codex state of an environment joint state (through its entry coordinate). -/
def jointA (s : JointA n mlSource KemSK P) : State n mlSource KemSK P × EntryCache := joint (s.1.entry, s.2)

/-- An environment computation run against the shared record World. -/
noncomputable def jointRunA {α : Type} (work : EnvM n (EA n mlSource KemSK P) α) : StateT (JointA n mlSource KemSK P) ProbComp α :=
  fun s => (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects (work.run s.1)).run s.2

/-- An environment leaf handler run against the shared record World. -/
noncomputable def jointOfA {κ : Type} {Leaf : OracleSpec κ} (leaf : QueryImpl Leaf (EnvM n (EA n mlSource KemSK P))) :
    QueryImpl Leaf (StateT (JointA n mlSource KemSK P) ProbComp) := fun query => jointRunA (leaf query)

private theorem jointRunA_zoom {α : Type} (work : StateT (State n mlSource KemSK P) (Env n) α) (s : JointA n mlSource KemSK P) :
    (jointRunA (zoom work)).run s =
      (fun r => (r.1, ({ s.1 with entry := r.2.1 }, r.2.2))) <$> (jointRun work).run (s.1.entry, s.2) := by
  change (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects
      ((fun result => (result.1, { s.1 with entry := result.2 })) <$> work.run s.1.entry)).run s.2 = _
  rw [simulateQ_map, StateT.run_map, jointRun_run, Functor.map_map, Functor.map_map]

/-- Commutation lifts through `zoom` to the environment state. -/
theorem commutes_zoom {α : Type} (j : StateT (State n mlSource KemSK P) (Env n) α)
    (c : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α) (commutes : Commutes j c) (s : JointA n mlSource KemSK P) :
    Prod.map id (maskJ ∘ jointA) <$> (jointRunA (zoom j)).run s = Prod.map id maskJ <$> (codexRun c).run (jointA s) := by
  rw [jointRunA_zoom, Functor.map_map]
  exact commutes (s.1.entry, s.2)

/-- Placement lifts through `zoom` to the environment state. -/
theorem placed_zoom {α : Type} (j : StateT (State n mlSource KemSK P) (Env n) α) (keeps : KeepsPlaced j)
    (s : JointA n mlSource KemSK P) (placed : Placed s.1) :
    ∀ r ∈ support ((jointRunA (zoom j)).run s), Placed r.2.1 := by
  intro r reached
  rw [jointRunA_zoom, support_map] at reached
  obtain ⟨inner, innerReached, rfl⟩ := reached
  exact keeps (s.1.entry, s.2) placed inner innerReached

/-! ## World-neutral requests -/

section Neutral
variable {κ : Type} {Leaf : OracleSpec κ}

/-- The neutral read commutes: both sides read the entry state with the record World erased. -/
theorem read_commutes (leafJ : QueryImpl Leaf (StateT (State n mlSource KemSK P) (Env n)))
    (leafC : QueryImpl Leaf (StateT (State n mlSource KemSK P) (OracleComp EntrySpec))) :
    Commutes (embedN leafJ (.inl .read)) (embedN leafC (.inl .read)) := by
  rintro ⟨e, w⟩
  rw [jointRun_run, codexRun_run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_read,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_read]
  simp only [simulateQ_pure, StateT.run_pure, map_pure]
  rfl

/-- A neutral write that keeps the entry table commutes (the lazy entry cache of the Codex side is not rewritten by a neutral write). -/
theorem write_commutes (leafJ : QueryImpl Leaf (StateT (State n mlSource KemSK P) (Env n)))
    (leafC : QueryImpl Leaf (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (written : State n mlSource KemSK P) (s : State n mlSource KemSK P × World n) (keeps : written.entries = s.1.entries) :
    Prod.map id (maskJ ∘ joint) <$> (jointRun (embedN leafJ (.inl (.write written)))).run s =
      Prod.map id maskJ <$> (codexRun (embedN leafC (.inl (.write written)))).run (joint s) := by
  rcases s with ⟨e, w⟩
  rw [jointRun_run, codexRun_run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_write,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_write]
  simp only [simulateQ_pure, StateT.run_pure, map_pure]
  change pure ((), maskJ (withWorld written w, OracleSpec.QueryCache.ofFn written.entries)) =
    pure ((), maskJ (withWorld written w, OracleSpec.QueryCache.ofFn e.entries))
  rw [keeps]

/-- The neutral write is input-congruent. -/
theorem write_input (leafC : QueryImpl Leaf (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (written : State n mlSource KemSK P) : Input (embedN leafC (.inl (.write written))) := by
  rintro ⟨e, cache⟩
  rw [codexRun_run, codexRun_run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_write,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_write]
  simp only [simulateQ_pure, StateT.run_pure, map_pure]
  change pure ((), maskJ (withWorld written (maskW e.world.world.1), cache)) =
    pure ((), maskJ (withWorld written e.world.world.1, cache))
  simp only [maskJ, maskE_withWorld]

/-- The neutral read is input-congruent up to the analysis view of its reply (its reply exposes the record-request journal). -/
theorem read_input (leafC : QueryImpl Leaf (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (x : State n mlSource KemSK P × EntryCache) :
    Prod.map maskE maskJ <$> (codexRun (embedN leafC (.inl .read))).run (maskJ x) =
      Prod.map maskE maskJ <$> (codexRun (embedN leafC (.inl .read))).run x := by
  rcases x with ⟨e, cache⟩
  rw [codexRun_run, codexRun_run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_read,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_read]
  simp only [simulateQ_pure, StateT.run_pure, map_pure]
  change pure (maskE (eraseWorld (maskE e)), maskJ (maskJ (e, cache))) = pure (maskE (eraseWorld e), maskJ (e, cache))
  rw [maskJ_idem]
  rfl

/-- Neutral requests keep the placeholder. -/
theorem neutral_placed (leafJ : QueryImpl Leaf (StateT (State n mlSource KemSK P) (Env n)))
    (query : (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.NeutralSpec
      (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P)).Domain) :
    KeepsPlaced (embedN leafJ (.inl query)) := by
  rintro ⟨e, w⟩ placed r reached
  cases query with
  | read =>
      rw [jointRun_run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_read] at reached
      simp only [simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at reached
      subst reached
      exact placed
  | write written =>
      rw [jointRun_run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_write] at reached
      simp only [simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at reached
      subst reached
      exact placed

/-- Get/put laws of the neutral requests on the flattened Codex side. -/
theorem codex_laws (leafC : QueryImpl Leaf (StateT (State n mlSource KemSK P) (OracleComp EntrySpec))) :
    GetPutLaws (fun query => codexOf (embedN leafC) (.inl query)) Prod.fst (fun x e => (e, x.2)) id := by
  refine ⟨fun x => ?_, fun e x => ?_, fun _ _ => rfl, fun _ => rfl⟩
  · change (codexRun (embedN leafC (.inl .read))).run x = _
    rw [codexRun_run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_read]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    rfl
  · change (codexRun (embedN leafC (.inl (.write e)))).run x = _
    rw [codexRun_run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_write]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    rfl

/-- Get/put laws of the neutral requests on the flattened joint side. -/
theorem joint_laws (leafJ : QueryImpl Leaf (StateT (State n mlSource KemSK P) (Env n))) :
    GetPutLaws (fun query => jointOf (embedN leafJ) (.inl query)) Prod.fst (fun s e => (e, s.2)) id := by
  refine ⟨fun s => ?_, fun e s => ?_, fun _ _ => rfl, fun _ => rfl⟩
  · change (jointRun (embedN leafJ (.inl .read))).run s = _
    rw [jointRun_run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_read]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    rfl
  · change (jointRun (embedN leafJ (.inl (.write e)))).run s = _
    rw [jointRun_run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_write]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    rfl

/-- Get/put laws of the zoomed neutral requests on the flattened environment side. -/
theorem jointA_laws (leafJ : QueryImpl Leaf (StateT (State n mlSource KemSK P) (Env n))) :
    GetPutLaws (fun query => jointOfA (fun query => zoom (embedN leafJ query)) (.inl query)) (·.1.entry)
      (fun s e => ({ s.1 with entry := e }, s.2)) id := by
  refine ⟨fun s => ?_, fun e s => ?_, fun _ _ => rfl, fun _ => rfl⟩
  · change (jointRunA (zoom (embedN leafJ (.inl .read)))).run s = _
    rw [jointRunA_zoom, jointRun_run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_read]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    rfl
  · change (jointRunA (zoom (embedN leafJ (.inl (.write e))))).run s = _
    rw [jointRunA_zoom, jointRun_run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.embedN_write]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    rfl

end Neutral

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.World' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.World

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.EntryCache' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.EntryCache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskLocal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskJ

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.EntryPlaced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.EntryPlaced

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codexRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codexRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codexOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codexOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.Commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.Commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.Input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.Input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.KeepsPlaced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.KeepsPlaced

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codexRun_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codexRun_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRun_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRun_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW_idem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW_idem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskJ_idem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskJ_idem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE_withWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE_withWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskJ_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskJ_joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.effects_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.effects_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.coins_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.coins_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.lazy_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.lazy_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.coins_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.coins_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.Outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.Outer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.outerOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.outerOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.withOuter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.withOuter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.OuterFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.OuterFree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE_withOuter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE_withOuter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codexLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codexLocal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codexLocal_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codexLocal_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.local_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.local_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.local_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.local_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.local_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.local_placed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.commute_simulate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.commute_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.input_simulate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.input_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.flatten_simulate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.flatten_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codexRun_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codexRun_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRun_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRun_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_placed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.Step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.Step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.local_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.local_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.JointA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.JointA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRunA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRunA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointOfA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointOfA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.commutes_zoom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.commutes_zoom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.placed_zoom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.placed_zoom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.read_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.read_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.write_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.write_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.write_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.write_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.read_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.read_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.neutral_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.neutral_placed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codex_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.codex_laws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.joint_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.joint_laws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointA_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointA_laws
