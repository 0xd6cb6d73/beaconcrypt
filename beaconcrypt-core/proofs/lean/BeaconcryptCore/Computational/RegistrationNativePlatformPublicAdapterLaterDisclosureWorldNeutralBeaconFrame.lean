-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer
/-! The Beacon frontend wrapper of the archival route A' World client (A-FA-16f, generic part).

Beacon creation and the Init bundle are the two quiet low callbacks that run a whole monad-generic Beacon frontend program (`EntryCallbacksQuiet.Frontend`: Beacon owners and the native environment journal as nested state over a leaf spec) inside the entry state. Both families wrap that program in the same Beacon frontend wrapper `coreBlock` (`EntryCallbacksQuiet.coreBlock` on the Codex side, `WorldInterpreterQuiet.coreBlock` on the World-client side, the callback-level form of the get/body/get/put wrapper `RegistrationNativeKemBeaconCompiler.beacon`): it reads the owners and the World-erased Local World (`RegistrationWorldAgreementCompiler.erase`, which drops the record World), runs the program under the leaf handler, and writes back the owners and the journal re-joined at the record World coordinate of the state the leaves left behind. The Codex wrapper additionally applies the native uniform-accounting mask (`EntryCallbacksQuiet.maskCore`) before and after the body; this mask rewrites the private accounting of the record World, so the Codex wrapper is related to the World-client wrapper by commutation under the analysis view (`WorldCommuteLocal.Step`), not by World neutrality.

This module proves three generic facts about the wrapper.

* `post_step`: a Step obligation for any pair of computations that run a family of Steps and then apply a post-processing of the reached state that agrees under the analysis view, with a Codex pre-processing absorbed by the analysis view and a key that the record World does not influence.
* `block_step`: the wrapper of both families satisfies the Step obligation for every leaf handler pair whose entry-state lifts satisfy it, provided the frontend program never reads the record-request journal (`JournalStable`, the property `RegistrationNativeBeaconEnvView.Stable` proves for the Beacon programs).
* `block_neutral`/`block_normal`: the World-client wrapper is, as a stateful computation, the World-neutral program `blockN` (World-erased read, body, World-preserving write) under `WorldInterpreter.embedN` of the entry-state lift of its leaf handler; `blockN` is a World-neutral normal form of the whole-state program `blockW` in the sense of `WorldNeutralServer.Neutralizes`.

No probability bound, cryptographic assumption or execution premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet (Core entryCore entryPut)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env worldOf withWorld localWorld embedN NSpec)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (Step Commutes Input KeepsPlaced EntryPlaced codexRun
  jointRun codexRun_run jointRun_run maskJ maskE joint codexLocal codexLocal_run simulate_step maskW maskW_mask maskW_idem World EntryCache)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer (WSpec getW putW readN writeN liftW liftN Neutralizes
  neutral_bind neutral_pure literal_neutral read_neutral modify_neutral joinW wholeId normal_form)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-! ## Run shapes -/

/-- The Codex run of a computation that runs `inner` from a pre-processed state and post-processes reply and state. -/
private theorem codexRun_shape {A B : Type} (C : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) B)
    (inner : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) A) (f : A → B)
    (post : A → State n mlSource KemSK P → State n mlSource KemSK P) (pre : State n mlSource KemSK P → State n mlSource KemSK P)
    (x : State n mlSource KemSK P × EntryCache) (shape : C.run x.1 = (fun r => (f r.1, post r.1 r.2)) <$> inner.run (pre x.1)) :
    (codexRun C).run x = (fun r => (f r.1, (post r.1 r.2.1, r.2.2))) <$> (codexRun inner).run (pre x.1, x.2) := by
  rw [codexRun_run, codexRun_run, shape, simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map]

/-- The joint run of a computation that runs `inner` and post-processes reply and state. -/
private theorem jointRun_shape {A B : Type} (J : StateT (State n mlSource KemSK P) (Env n) B)
    (inner : StateT (State n mlSource KemSK P) (Env n) A) (f : A → B)
    (post : A → State n mlSource KemSK P → State n mlSource KemSK P)
    (s : State n mlSource KemSK P × World n) (shape : J.run s.1 = (fun r => (f r.1, post r.1 r.2)) <$> inner.run s.1) :
    (jointRun J).run s = (fun r => (f r.1, (post r.1 r.2.1, r.2.2))) <$> (jointRun inner).run s := by
  rw [jointRun_run, jointRun_run, shape, simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map]

/-- The masked Codex outcome of an input-congruent computation depends only on the masked input. -/
private theorem input_eq {A : Type} (c : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) A) (input : Input c)
    (x y : State n mlSource KemSK P × EntryCache) (same : maskJ x = maskJ y) :
    Prod.map id maskJ <$> (codexRun c).run x = Prod.map id maskJ <$> (codexRun c).run y := by
  rw [← input x, same, input y]

/-! ## A generic post-processing step -/

/-- A Step for a pair of computations that run a family of Steps at a key the record World does not influence and then post-process the reached state, when the Codex pre-processing and both post-processings agree under the analysis view and the joint post-processing keeps the record World coordinate. `keyed` is the only place where the Codex key may differ on a masked input; it is discharged for the Beacon wrapper by journal stability. -/
theorem post_step {K A B : Type} (sj : K → StateT (State n mlSource KemSK P) (Env n) A)
    (sc : K → StateT (State n mlSource KemSK P) (OracleComp EntrySpec) A) (steps : ∀ k, Step (sj k) (sc k))
    (key : State n mlSource KemSK P → K) (keyWorld : ∀ e w, key (withWorld e w) = key e)
    (f : A → B) (postJ postC : A → State n mlSource KemSK P → State n mlSource KemSK P)
    (pre : State n mlSource KemSK P → State n mlSource KemSK P)
    (J : StateT (State n mlSource KemSK P) (Env n) B) (C : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) B)
    (jointShape : ∀ e, J.run e = (fun r => (f r.1, postJ r.1 r.2)) <$> (sj (key e)).run e)
    (codexShape : ∀ e, C.run e = (fun r => (f r.1, postC r.1 r.2)) <$> (sc (key e)).run (pre e))
    (preMask : ∀ e, maskE (pre e) = maskE e)
    (postMask : ∀ v x, maskE (postC v (maskE x)) = maskE (postC v x))
    (postWorld : ∀ v x w, maskE (withWorld (postJ v x) w) = maskE (postC v (withWorld x w)))
    (postEntries : ∀ v x, (postJ v x).entries = x.entries)
    (postPlaced : ∀ v x, worldOf (postJ v x) = worldOf x)
    (keyed : ∀ e z, (fun r => (f r.1, maskJ (postC r.1 r.2.1, r.2.2))) <$> (codexRun (sc (key (maskE e)))).run z =
      (fun r => (f r.1, maskJ (postC r.1 r.2.1, r.2.2))) <$> (codexRun (sc (key e))).run z) :
    Step J C := by
  -- the Codex post-processing seen through the analysis view depends only on the masked reached state
  have outer : ∀ (k : K) (z : State n mlSource KemSK P × EntryCache),
      (fun r => (f r.1, maskJ (postC r.1 r.2.1, r.2.2))) <$> (codexRun (sc k)).run z =
        (fun r => (f r.1, maskJ (postC r.1 r.2.1, r.2.2))) <$> (Prod.map id maskJ <$> (codexRun (sc k)).run z) := by
    intro k z
    rw [Functor.map_map]
    congr 1
    funext r
    simp only [Prod.map, id_eq, maskJ, postMask]
  -- the Codex pre-processing is absorbed by the analysis view
  have absorbed : ∀ (k : K) (e : State n mlSource KemSK P) (cache : EntryCache),
      (fun r => (f r.1, maskJ (postC r.1 r.2.1, r.2.2))) <$> (codexRun (sc k)).run (pre e, cache) =
        (fun r => (f r.1, maskJ (postC r.1 r.2.1, r.2.2))) <$> (codexRun (sc k)).run (e, cache) := by
    intro k e cache
    rw [outer, outer, input_eq _ (steps k).input (pre e, cache) (e, cache) (by simp only [maskJ, preMask])]
  refine ⟨fun s => ?_, fun x => ?_, fun s placed r reached => ?_⟩
  · rcases s with ⟨e, w⟩
    rw [jointRun_shape J (sj (key e)) f postJ (e, w) (jointShape e),
      codexRun_shape C (sc (key (joint (e, w)).1)) f postC pre (joint (e, w)) (codexShape _), Functor.map_map, Functor.map_map]
    have viaJoint : (fun a : A × (State n mlSource KemSK P × World n) => Prod.map id (maskJ ∘ joint) (f a.1, (postJ a.1 a.2.1, a.2.2))) =
        (fun r : A × (State n mlSource KemSK P × EntryCache) => (f r.1, maskJ (postC r.1 r.2.1, r.2.2))) ∘
          Prod.map id (maskJ ∘ joint) := by
      funext r
      simp only [Function.comp, Prod.map, id_eq, maskJ, joint, postWorld, postEntries, postMask]
    have viaCodex : (fun a : A × (State n mlSource KemSK P × EntryCache) => Prod.map id maskJ (f a.1, (postC a.1 a.2.1, a.2.2))) =
        (fun r : A × (State n mlSource KemSK P × EntryCache) => (f r.1, maskJ (postC r.1 r.2.1, r.2.2))) := rfl
    rw [viaJoint, viaCodex, comp_map, (steps (key e)).commutes (e, w), ← outer]
    change _ = _ <$> (codexRun (sc (key (withWorld e w)))).run (pre (withWorld e w), OracleSpec.QueryCache.ofFn e.entries)
    rw [keyWorld, absorbed]
    rfl
  · rcases x with ⟨e, cache⟩
    rw [codexRun_shape C (sc (key (maskJ (e, cache)).1)) f postC pre (maskJ (e, cache)) (codexShape _),
      codexRun_shape C (sc (key (e, cache).1)) f postC pre (e, cache) (codexShape _), Functor.map_map, Functor.map_map]
    have viaCodex : (fun a : A × (State n mlSource KemSK P × EntryCache) => Prod.map id maskJ (f a.1, (postC a.1 a.2.1, a.2.2))) =
        (fun r : A × (State n mlSource KemSK P × EntryCache) => (f r.1, maskJ (postC r.1 r.2.1, r.2.2))) := rfl
    rw [viaCodex]
    change _ <$> (codexRun (sc (key (maskE e)))).run (pre (maskE e), cache) = _ <$> (codexRun (sc (key e))).run (pre e, cache)
    rw [keyed, absorbed, absorbed, outer, outer (key e) (e, cache), input_eq _ (steps (key e)).input (maskE e, cache) (e, cache)]
    simp only [maskJ, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskLocal, maskW_idem]
  · rcases s with ⟨e, w⟩
    rw [jointRun_shape J (sj (key e)) f postJ (e, w) (jointShape e), support_map] at reached
    obtain ⟨inner, inSupport, rfl⟩ := reached
    change worldOf (postJ inner.1 inner.2.1) = _
    rw [postPlaced]
    exact (steps (key e)).placed (e, w) placed inner inSupport


/-! ## The Beacon frontend wrapper -/

/-- The native environment journal passed through a Beacon frontend program. -/
abbrev Journal := RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State

/-- A Beacon frontend program (`EntryCallbacksQuiet.Frontend`, owners and environment journal over a leaf spec) never reads the record-request journal of its environment state: erasing it in the input erases it in the output and changes nothing else (the run form of `RegistrationNativeBeaconEnvView.Stable`). -/
def JournalStable {κ V : Type} {spec : OracleSpec κ}
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V) : Prop :=
  ∀ (owners : RegistrationNativeBeaconFrontend.State mlSource) (env : Journal),
    Prod.map id RegistrationNativeBeaconEnvView.erase <$> (work.run owners).run env =
      Prod.map id RegistrationNativeBeaconEnvView.erase <$> (work.run owners).run (RegistrationNativeBeaconEnvView.erase env)

/-- The entry-state lift of a World-client quiet-coordinate leaf handler. -/
def leafJ {κ : Type} {spec : OracleSpec κ} (hj : QueryImpl spec (StateT (Core n mlSource KemSK P) (Env n))) :
    QueryImpl spec (StateT (State n mlSource KemSK P) (Env n)) := fun query =>
  RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (hj query)

/-- The entry-state lift of a Codex quiet-coordinate leaf handler, with its coins lifted into the entry oracle. -/
noncomputable def leafC {κ : Type} {spec : OracleSpec κ} (hc : QueryImpl spec (StateT (Core n mlSource KemSK P) ProbComp)) :
    QueryImpl spec (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)) := fun query =>
  codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom (hc query))

/-- Simulating the entry-state lift of a World-client quiet-coordinate handler is the zoomed simulation of the handler. -/
private theorem joint_zoom_simulate {κ α : Type} {spec : OracleSpec κ} (hj : QueryImpl spec (StateT (Core n mlSource KemSK P) (Env n)))
    (work : OracleComp spec α) (e : State n mlSource KemSK P) :
    (simulateQ (leafJ hj) work).run e = (fun r => (r.1, entryPut e r.2)) <$> (simulateQ hj work).run (entryCore e) := by
  induction work using OracleComp.inductionOn generalizing e with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    change ((fun r => (r.1, entryPut e r.2)) <$> (hj query).run (entryCore e)) >>= _ = _
    rw [bind_map_left]
    refine bind_congr fun r => ?_
    rw [ih]
    rfl

/-- Simulating the entry-state lift of a Codex quiet-coordinate handler is the zoomed simulation of the handler. -/
private theorem quiet_zoom_simulate {κ α : Type} {spec : OracleSpec κ} (hc : QueryImpl spec (StateT (Core n mlSource KemSK P) ProbComp))
    (work : OracleComp spec α) (e : State n mlSource KemSK P) :
    (simulateQ (fun query => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom (hc query)) work).run e =
      (fun r => (r.1, entryPut e r.2)) <$> (simulateQ hc work).run (entryCore e) := by
  induction work using OracleComp.inductionOn generalizing e with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    change ((fun r => (r.1, entryPut e r.2)) <$> (hc query).run (entryCore e)) >>= _ = _
    rw [bind_map_left]
    refine bind_congr fun r => ?_
    rw [ih]
    rfl

/-- Simulating a handler whose coins are lifted into the entry oracle is the lift of the plain simulation. -/
private theorem lift_simulate {κ α : Type} {spec : OracleSpec κ} (h : QueryImpl spec (StateT (State n mlSource KemSK P) ProbComp))
    (work : OracleComp spec α) (e : State n mlSource KemSK P) :
    (simulateQ (fun query => codexLocal (h query)) work).run e = OracleComp.liftComp ((simulateQ h work).run e) EntrySpec := by
  induction work using OracleComp.inductionOn generalizing e with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, OracleComp.liftComp_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, OracleComp.liftComp_bind]
    exact bind_congr fun r => ih r.1 r.2

/-- Simulating `leafC` is the lifted zoomed simulation of the Codex quiet-coordinate handler. -/
private theorem leafC_simulate {κ α : Type} {spec : OracleSpec κ} (hc : QueryImpl spec (StateT (Core n mlSource KemSK P) ProbComp))
    (work : OracleComp spec α) (e : State n mlSource KemSK P) :
    (simulateQ (leafC hc) work).run e =
      OracleComp.liftComp ((fun r => (r.1, entryPut e r.2)) <$> (simulateQ hc work).run (entryCore e)) EntrySpec := by
  rw [← quiet_zoom_simulate]
  exact lift_simulate _ work e

/-- The key of the wrapper: owners and World-erased Local World of the entry state. -/
def blockKey (e : State n mlSource KemSK P) : RegistrationNativeBeaconFrontend.State mlSource × Journal :=
  (e.beacons, RegistrationWorldAgreementCompiler.erase e.world)

/-- The frontend program at a key. -/
def blockProgram {κ V : Type} {spec : OracleSpec κ}
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V)
    (key : RegistrationNativeBeaconFrontend.State mlSource × Journal) :
    OracleComp spec ((V × RegistrationNativeBeaconFrontend.State mlSource) × Journal) :=
  (work.run key.1).run key.2

/-- The World-client write-back of the wrapper: owners and journal re-joined at the kept record World coordinate. -/
def postJ {V : Type} (v : (V × RegistrationNativeBeaconFrontend.State mlSource) × Journal) (x : State n mlSource KemSK P) :
    State n mlSource KemSK P :=
  { x with beacons := v.1.2, world := RegistrationWorldAgreementCompiler.join v.2 (localWorld x.world) }

/-- The native uniform-accounting mask of the Codex wrapper, on the entry state. -/
def maskQ (x : State n mlSource KemSK P) : State n mlSource KemSK P :=
  { x with world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal x.world }

/-- The Codex write-back of the wrapper: masked reread, owners and journal re-joined at the masked record World, masked write. -/
def postC {V : Type} (v : (V × RegistrationNativeBeaconFrontend.State mlSource) × Journal) (x : State n mlSource KemSK P) :
    State n mlSource KemSK P :=
  maskQ { maskQ x with beacons := v.1.2, world := RegistrationWorldAgreementCompiler.join v.2 (maskQ x).world.world.1 }

/-- The World-client wrapper in the entry state: the frontend program at `blockKey` under `leafJ`, then `postJ`. -/
private theorem joint_block_run {κ V R : Type} {spec : OracleSpec κ} (hj : QueryImpl spec (StateT (Core n mlSource KemSK P) (Env n)))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V) (finish : V → R)
    (e : State n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock hj work finish)).run e =
      (fun r => (finish r.1.1.1, postJ r.1 r.2)) <$> (simulateQ (leafJ hj) (blockProgram work (blockKey e))).run e := by
  rw [joint_zoom_simulate]
  change (fun result => (result.1, entryPut e result.2)) <$> ((simulateQ hj (blockProgram work (blockKey e))).run (entryCore e) >>=
    fun result => pure (finish result.1.1.1, { result.2 with
      beacons := result.1.1.2
      world := RegistrationWorldAgreementCompiler.join result.1.2 (localWorld result.2.world) })) = _
  rw [bind_pure_comp, Functor.map_map, Functor.map_map]
  rfl

/-- The Codex wrapper in the entry state: the frontend program at `blockKey` under `leafC` from the masked state, then `postC`. -/
private theorem codex_block_run {κ V R : Type} {spec : OracleSpec κ} (hc : QueryImpl spec (StateT (Core n mlSource KemSK P) ProbComp))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V) (finish : V → R)
    (e : State n mlSource KemSK P) :
    (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.coreBlock hc work finish))).run e =
      (fun r => (finish r.1.1.1, postC r.1 r.2)) <$> (simulateQ (leafC hc) (blockProgram work (blockKey e))).run (maskQ e) := by
  rw [leafC_simulate, codexLocal_run, ← OracleComp.liftComp_map]
  congr 1
  change (fun result => (result.1, entryPut e result.2)) <$>
    ((simulateQ hc (blockProgram work (blockKey e))).run (entryCore (maskQ e)) >>= fun result => pure (finish result.1.1.1,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskCore
        { RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskCore result.2 with
          beacons := result.1.1.2
          world := RegistrationWorldAgreementCompiler.join result.1.2
            (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskCore result.2).world.world.1 })) = _
  rw [bind_pure_comp, Functor.map_map, Functor.map_map]
  rfl

/-- The Codex run of a mapped computation maps the reply. -/
private theorem codexRun_map' {α β : Type} (f : α → β) (c : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α)
    (x : State n mlSource KemSK P × EntryCache) :
    (codexRun (f <$> c)).run x = Prod.map f id <$> (codexRun c).run x := by
  rw [codexRun_run, codexRun_run, StateT.run_map, simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map]
  rfl

/-- The Beacon frontend wrapper of both families satisfies the Step obligation, for every pair of quiet-coordinate leaf handlers whose entry-state lifts satisfy it and every journal-stable frontend program. -/
theorem block_step {κ V R : Type} {spec : OracleSpec κ} (hj : QueryImpl spec (StateT (Core n mlSource KemSK P) (Env n)))
    (hc : QueryImpl spec (StateT (Core n mlSource KemSK P) ProbComp)) (steps : ∀ query, Step (leafJ hj query) (leafC hc query))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V)
    (stable : JournalStable work) (finish : V → R) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock hj work finish))
      (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.coreBlock hc work finish))) := by
  refine post_step (fun k => simulateQ (leafJ hj) (blockProgram work k)) (fun k => simulateQ (leafC hc) (blockProgram work k))
    (fun k => simulate_step _ _ steps _) blockKey (fun _ _ => rfl) (fun v => finish v.1.1) postJ postC maskQ _ _
    (joint_block_run hj work finish) (codex_block_run hc work finish)
    (fun e => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE_quiet e) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) ?_
  · intro v x
    simp only [maskE, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskLocal, postC, maskQ,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal, RegistrationWorldAgreementCompiler.join,
      maskW_mask, maskW_idem]
  · intro v x w
    simp only [maskE, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskLocal, postC, postJ, maskQ,
      withWorld, localWorld, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal,
      RegistrationWorldAgreementCompiler.join, maskW_mask]
  · intro e z
    let erase : (V × RegistrationNativeBeaconFrontend.State mlSource) × Journal → (V × RegistrationNativeBeaconFrontend.State mlSource) × Journal :=
      Prod.map id RegistrationNativeBeaconEnvView.erase
    have factor : ∀ (k : RegistrationNativeBeaconFrontend.State mlSource × Journal),
        (fun r => (finish r.1.1.1, maskJ (postC r.1 r.2.1, r.2.2))) <$> (codexRun (simulateQ (leafC hc) (blockProgram work k))).run z =
          (fun r => (finish r.1.1.1, maskJ (postC r.1 r.2.1, r.2.2))) <$>
            (codexRun (simulateQ (leafC hc) (erase <$> blockProgram work k))).run z := by
      intro k
      rw [simulateQ_map, codexRun_map', Functor.map_map]
      rfl
    change _ <$> (codexRun (simulateQ (leafC hc) (blockProgram work (e.beacons,
      RegistrationNativeBeaconEnvView.erase (RegistrationWorldAgreementCompiler.erase e.world))))).run z = _
    rw [factor, factor]
    exact congrArg (fun program => (fun r => (finish r.1.1.1, maskJ (postC r.1 r.2.1, r.2.2))) <$>
      (codexRun (simulateQ (leafC hc) program)).run z) (stable e.beacons (RegistrationWorldAgreementCompiler.erase e.world)).symm

/-! ## World-neutral normal form of the World-client wrapper -/

/-- The World-client Beacon frontend wrapper as a whole-state program over its leaf spec: whole read, the frontend program at the owners and World-erased Local World of that read, whole reread, whole write of the reread state with owners and journal re-joined at its record World coordinate (the callback-level get/body/get/put of `RegistrationNativeKemBeaconCompiler.beacon`). -/
noncomputable def blockW {κ V R : Type} {spec : OracleSpec κ}
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V) (finish : V → R) :
    OracleComp (WSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) spec) R :=
  getW >>= fun e => simulateQ liftW (blockProgram work (blockKey e)) >>= fun r =>
    (getW >>= fun x => putW (postJ r x)) >>= fun _ => pure (finish r.1.1)

/-- The World-neutral normal form of `blockW`: World-erased read, the same frontend program, World-erased reread and World-preserving write. -/
noncomputable def blockN {κ V R : Type} {spec : OracleSpec κ}
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V) (finish : V → R) :
    OracleComp (NSpec (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) spec) R :=
  readN >>= fun e => simulateQ liftN (blockProgram work (blockKey e)) >>= fun r =>
    (readN >>= fun x => writeN (postJ r x)) >>= fun _ => pure (finish r.1.1)

/-- Every program satisfies the trivial query predicate. -/
theorem allQueries_true {κ α : Type} {spec : OracleSpec κ} (work : OracleComp spec α) :
    work.AllQueriesSatisfy (fun _ => True) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih => exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, ih⟩

/-- `blockN` is a World-neutral normal form of `blockW`: the first read is World-blind (the key drops the record World) and the write-back keeps the record World. -/
theorem block_neutral {κ V R : Type} {spec : OracleSpec κ}
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V) (finish : V → R) :
    Neutralizes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) (fun _ => True) (blockW work finish) (blockN work finish) :=
  read_neutral _ (fun _ _ => rfl) _ fun _ => neutral_bind (literal_neutral _ (allQueries_true _)) fun r =>
    neutral_bind (modify_neutral (fun x => postJ r x) (fun _ _ => rfl)) fun _ => neutral_pure _

/-- Leaf queries lifted to the whole-state spec are answered by the leaf interpreter. -/
private theorem simulate_liftW {κ α S : Type} {m : Type → Type} [Monad m] [LawfulMonad m] {spec : OracleSpec κ}
    (whole : QueryImpl (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.WholeSpec (n := n) (mlSource := mlSource)
      (KemSK := KemSK) (P := P)) (StateT S m))
    (leaf : QueryImpl spec (StateT S m)) (work : OracleComp spec α) :
    simulateQ (joinW whole leaf) (simulateQ liftW work) = simulateQ leaf work := by
  rw [← QueryImpl.simulateQ_compose]
  apply congrArg (fun handler => simulateQ handler work)
  funext query
  exact simulateQ_spec_query (joinW whole leaf) (.inr query)

/-- The World-client Beacon frontend wrapper is the whole-state program `blockW` under the identity whole-state interpreter of the entry state and the entry-state lift of its leaf handler. -/
theorem block_source {κ V R : Type} {spec : OracleSpec κ} (hj : QueryImpl spec (StateT (Core n mlSource KemSK P) (Env n)))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V) (finish : V → R) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock hj work finish) =
      simulateQ (joinW wholeId (leafJ hj)) (blockW work finish) := by
  funext e
  change (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock hj work finish)).run e =
    (simulateQ (joinW wholeId (leafJ hj)) (blockW work finish)).run e
  rw [joint_block_run]
  simp only [blockW, simulateQ_bind, simulate_liftW, StateT.run_bind, simulateQ_pure, StateT.run_pure]
  change _ = (simulateQ (leafJ hj) (blockProgram work (blockKey e))).run e >>= fun r => pure (finish r.1.1.1, postJ r.1 r.2)
  rw [bind_pure_comp]

/-- The World-client Beacon frontend wrapper is its leaf handler under `WorldInterpreter.embedN` applied to the World-neutral program `blockN`: its state accesses read only the World-erased entry state and write back keeping the record World. -/
theorem block_normal {κ V R : Type} {spec : OracleSpec κ} (hj : QueryImpl spec (StateT (Core n mlSource KemSK P) (Env n)))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V) (finish : V → R) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock hj work finish) =
      simulateQ (embedN (leafJ hj)) (blockN work finish) := by
  rw [block_source]
  exact normal_form (block_neutral work finish) (leafJ hj)

/-- A program of leaf queries lifted to the World-neutral request spec and interpreted by `embedN` is the program interpreted by the leaf handler. -/
theorem literal_program_normal {κ α : Type} {spec : OracleSpec κ} {m : Type → Type} [Monad m] [LawfulMonad m]
    (leaf : QueryImpl spec (StateT (State n mlSource KemSK P) m)) (work : OracleComp spec α) :
    simulateQ (embedN leaf) (simulateQ liftN work) = simulateQ leaf work := by
  rw [← QueryImpl.simulateQ_compose]
  apply congrArg (fun handler => simulateQ handler work)
  funext query
  exact simulateQ_spec_query (embedN leaf) (.inr query)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon

/-! ## Value dependency guards -/

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.post_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE_quiet, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW_mask]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_normal includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.normal_form, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.read_neutral, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralServer.modify_neutral]

/-! ## Axiom dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.post_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.post_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.Journal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.Journal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.JournalStable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.JournalStable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.leafJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.leafJ

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.leafC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.leafC

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.blockKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.blockKey

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.blockProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.blockProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.postJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.postJ

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.maskQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.maskQ

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.postC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.postC

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.blockW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.blockW

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.blockN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.blockN

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.allQueries_true' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.allQueries_true

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_neutral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_neutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.block_normal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.literal_program_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldNeutralBeacon.literal_program_normal
