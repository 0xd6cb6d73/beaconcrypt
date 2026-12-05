-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocalAccept
/-! Per-leaf commutation of the Beacon agreement leaves of Finish (A-FA-16b, Finish part).

The Beacon agreement of the entry Finish callback runs the actual Beacon Word primitive routing `EntryCallbacksFinish.kernelBeacon` on the tail of the entry state: the owner-local classical primitives (conversion, generation, DH, decapsulation inputs) draw their coins through the actual record-World coin effect followed by the native uniform-accounting mask (`EntryCallbacksFinish.worldTail`), the ordinary KEM pool and encapsulation queries use the early provider (encapsulation through it iff the session is exposed, literal encapsulation otherwise), and the root primitive is unreachable. Its World-external mirror `WorldInterpreterLeaves.kernelBeacon` draws the same coins as EnvEffects coins and leaves the record World coordinate of the tail alone.

On the tail, `TailStep j c` collects the three obligations: commutation of the joint tail computation `j` (run against the shared World) with the Codex tail computation `c` (run on the tail whose record World is that World) under the tail analysis view `maskT`, input congruence of `c`, and tail freedom of `j` (it never reads or writes the record World and the record-request journal of the tail, which gives placement). The coin leaf is handled by `worldTail_coins` (the Codex coin interpreter on the tail is the masked World coin interpreter on the record World) and `masked_coins` (masked World coins and EnvEffects coins have the same masked outcome: the plain coins with the masked World). The remaining leaves are World-free (`tail_local_step`). Leafwise steps glue to the whole Beacon agreement interpreter (`tailStep_simulate`, `tailStep_pre`), and `tail_lift_step` lifts a tail step through the tail lens of the agreement driver to a `Step` on the entry state; `finish_old_step` is the instance for every Beacon owner and one-time key, and `finishDriver_step` the full driver lift with the presence leaf. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal
open PqxdhSecretInputKdf (HmacSha512)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec leave)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env worldOf withWorld placeholder liftLocal coins)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-! ## Tail views -/

/-- The tail with its record World replaced. -/
def setWorld (t : Tail n mlSource KemSK P) (w : World n) : Tail n mlSource KemSK P :=
  { t with world := { t.world with world := (w, t.world.world.2) } }

/-- The analysis view of a tail (only its Local World changes). -/
def maskT (t : Tail n mlSource KemSK P) : Tail n mlSource KemSK P := { t with world := maskLocal t.world }

theorem maskT_idem (t : Tail n mlSource KemSK P) : maskT (maskT t) = maskT t := by
  simp only [maskT, maskLocal, maskW_idem]

theorem maskT_setWorld (t : Tail n mlSource KemSK P) (w : World n) : maskT (setWorld t (maskW w)) = maskT (setWorld t w) := by
  simp only [maskT, maskLocal, setWorld, maskW_idem]

theorem maskT_withOuterT (t : Tail n mlSource KemSK P) (w : World n)
    (requests requests' : List RegistrationWorldAgreement.RecordCall) :
    maskT (withOuterT t (maskW w, requests)) = maskT (withOuterT t (w, requests')) := by
  simp only [maskT, maskLocal, withOuterT, maskW_idem]

theorem maskW_mask (w : World n) : maskW (RegistrationNativeKemWorldUniform.mask w) = maskW w := by
  simp only [maskW, RegistrationNativeKemWorldUniform.mask, RegistrationNativeWorldView.project,
    RegistrationNativeWorldView.eraseNative, RegistrationWorldCoinCompiler.eraseCoin]

/-- A World-external tail computation run against the shared record World. -/
noncomputable def jointRunT {α : Type} (work : StateT (Tail n mlSource KemSK P) (Env n) α) :
    StateT (Tail n mlSource KemSK P × World n) ProbComp α := fun s =>
  (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects (work.run s.1)).run s.2

theorem jointRunT_run {α : Type} (work : StateT (Tail n mlSource KemSK P) (Env n) α) (s : Tail n mlSource KemSK P × World n) :
    (jointRunT work).run s =
      (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects (work.run s.1)).run s.2 := rfl

/-- Tail commutation: the masked Codex image of the joint tail outcome is the masked Codex tail outcome. -/
def TailCommutes {α : Type} (j : StateT (Tail n mlSource KemSK P) (Env n) α) (c : StateT (Tail n mlSource KemSK P) ProbComp α) :
    Prop :=
  ∀ s : Tail n mlSource KemSK P × World n,
    Prod.map id (maskT ∘ fun s : Tail n mlSource KemSK P × World n => setWorld s.1 s.2) <$> (jointRunT j).run s =
      Prod.map id maskT <$> c.run (setWorld s.1 s.2)

/-- Tail input congruence of a Codex tail computation. -/
def TailInput {α : Type} (c : StateT (Tail n mlSource KemSK P) ProbComp α) : Prop :=
  ∀ t, Prod.map id maskT <$> c.run (maskT t) = Prod.map id maskT <$> c.run t

/-- The three tail obligations. -/
structure TailStep {α : Type} (j : StateT (Tail n mlSource KemSK P) (Env n) α) (c : StateT (Tail n mlSource KemSK P) ProbComp α) :
    Prop where
  commutes : TailCommutes j c
  input : TailInput c
  free : TailFree j

/-! ## Gluing -/

/-- Leafwise tail steps give the tail step of every simulated program. -/
theorem tailStep_simulate {κ α : Type} {spec : OracleSpec κ}
    (hj : QueryImpl spec (StateT (Tail n mlSource KemSK P) (Env n))) (hc : QueryImpl spec (StateT (Tail n mlSource KemSK P) ProbComp))
    (steps : ∀ query, TailStep (hj query) (hc query)) (work : OracleComp spec α) :
    TailStep (simulateQ hj work) (simulateQ hc work) := by
  refine ⟨fun s => ?_, fun t => ?_, tailFree_simulate hj (fun query => (steps query).free) work⟩
  · have flat : (jointRunT (simulateQ hj work)).run s = (simulateQ (fun query => jointRunT (hj query)) work).run s :=
      flatten_simulate PqxdhRecordLiftWorld.effects hj work s.1 s.2
    rw [flat]
    exact commute_simulate (fun query => jointRunT (hj query)) hc (fun s => setWorld s.1 s.2) maskT
      (fun query => (steps query).commutes) (fun query => (steps query).input) work s
  · exact input_simulate hc maskT maskT_idem (fun query => (steps query).input) work t

/-- Precomposition with a tail update that commutes with the World replacement, the mask and the outer update. -/
theorem tailStep_pre {α : Type} (update : Tail n mlSource KemSK P → Tail n mlSource KemSK P)
    (set : ∀ t w, update (setWorld t w) = setWorld (update t) w) (masked : ∀ t, update (maskT t) = maskT (update t))
    (outer : ∀ t o, update (withOuterT t o) = withOuterT (update t) o)
    (j : StateT (Tail n mlSource KemSK P) (Env n) α) (c : StateT (Tail n mlSource KemSK P) ProbComp α) (step : TailStep j c) :
    TailStep (fun t => j.run (update t)) (fun t => c.run (update t)) := by
  refine ⟨fun s => ?_, fun t => ?_, fun t o => ?_⟩
  · change Prod.map id _ <$> (jointRunT j).run (update s.1, s.2) = Prod.map id maskT <$> c.run (update (setWorld s.1 s.2))
    rw [set]
    exact step.commutes (update s.1, s.2)
  · change Prod.map id maskT <$> c.run (update (maskT t)) = Prod.map id maskT <$> c.run (update t)
    rw [masked]
    exact step.input (update t)
  · change j.run (update (withOuterT t o)) = _ <$> j.run (update t)
    rw [outer]
    exact step.free (update t) o

/-! ## World-free tail leaves -/

/-- A tail computation with EnvEffects coins, run against the World, is its plain run with the masked World. -/
theorem local_tail_joint {α : Type} (c : StateT (Tail n mlSource KemSK P) ProbComp α) (t : Tail n mlSource KemSK P) (w : World n) :
    Prod.map id (maskT ∘ fun s : Tail n mlSource KemSK P × World n => setWorld s.1 s.2) <$> (jointRunT (liftLocal (n := n) c)).run (t, w) =
      (fun v => (v.1, maskT (setWorld v.2 w))) <$> c.run t := by
  rw [jointRunT_run]
  change Prod.map id _ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ PqxdhRecordLiftWorld.effects (coins (n := n) (c.run t))).run w) = _
  calc Prod.map id (maskT ∘ fun s : Tail n mlSource KemSK P × World n => setWorld s.1 s.2) <$>
        ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects (coins (n := n) (c.run t))).run w)
      = (fun r => (r.1.1, maskT (setWorld r.1.2 r.2))) <$>
          (Prod.map id maskW <$> (simulateQ PqxdhRecordLiftWorld.effects (coins (n := n) (c.run t))).run w) := by
        rw [Functor.map_map, Functor.map_map]
        congr 1
        funext r
        exact congrArg (Prod.mk r.1.1) (maskT_setWorld r.1.2 r.2).symm
    _ = (fun v => (v.1, maskT (setWorld v.2 w))) <$> c.run t := by
        rw [coins_mask, Functor.map_map]
        congr 1
        funext v
        exact congrArg (Prod.mk v.1) (maskT_setWorld v.2 w)

/-- A World-free tail leaf with EnvEffects coins on the joint side and plain coins on the Codex side satisfies the tail obligations. -/
theorem tail_local_step {α : Type} (c : StateT (Tail n mlSource KemSK P) ProbComp α) (free : TailFree c) :
    TailStep (liftLocal (n := n) c) c := by
  have self : ∀ t, c.run t = (fun r => (r.1, withOuterT r.2 (t.world.world.1, t.world.recordRequests))) <$> c.run t :=
    fun t => free t (t.world.world.1, t.world.recordRequests)
  refine ⟨fun s => ?_, fun t => ?_, fun t o => ?_⟩
  · rcases s with ⟨t, w⟩
    rw [local_tail_joint]
    change _ = Prod.map id maskT <$> c.run (withOuterT t (w, t.world.recordRequests))
    rw [free, self t, Functor.map_map, Functor.map_map, Functor.map_map]
    rfl
  · change Prod.map id maskT <$> c.run (withOuterT t (maskW t.world.world.1, [])) = _
    rw [free, self t, Functor.map_map, Functor.map_map, Functor.map_map]
    congr 1
    funext v
    exact congrArg (Prod.mk v.1) (maskT_withOuterT _ _ _ _)
  · change coins (n := n) (c.run (withOuterT t o)) = _ <$> coins (n := n) (c.run t)
    rw [free]
    exact simulateQ_map _ _ _

/-- A lifted coin computation is the World-free lift of the lifted plain coins. -/
theorem lift_local {α : Type} (work : ProbComp α) :
    (StateT.lift (coins (n := n) work) : StateT (Tail n mlSource KemSK P) (Env n) α) = liftLocal (StateT.lift work) := by
  funext t
  change coins (n := n) work >>= (fun a => pure (a, t)) = coins (n := n) (work >>= fun a => pure (a, t))
  rw [show coins (n := n) (work >>= fun a => pure (a, t)) =
      coins (n := n) work >>= fun a => coins (n := n) (pure (a, t)) from simulateQ_bind _ _ _]
  rfl

/-- A pure tail leaf is the World-free lift of itself. -/
theorem pure_local {α : Type} (value : α) :
    (pure value : StateT (Tail n mlSource KemSK P) (Env n) α) = liftLocal (pure value) := by
  funext t
  rfl

/-! ## The coin leaf -/

/-- The World coin effect followed by the native uniform-accounting mask, on the record World. -/
noncomputable def maskedCoin : QueryImpl unifSpec (StateT (World n) ProbComp) := fun coin => StateT.mk fun w =>
  Prod.map id RegistrationNativeKemWorldUniform.mask <$> (PqxdhRecordLiftWorld.effects (.inl coin)).run w

/-- The Codex Beacon coin interpreter on a tail is the masked World coin interpreter on its record World. -/
theorem worldTail_coins {α : Type} (work : ProbComp α) (t : Tail n mlSource KemSK P) (w : World n) :
    (simulateQ (fun coin => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.worldTail
      (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) (.inl coin)) work).run (setWorld t w) =
      Prod.map id (setWorld t) <$> (simulateQ maskedCoin work).run w := by
  refine (OracleComp.map_run_simulateQ_eq_of_query_map_eq maskedCoin _ (setWorld t) (fun coin w' => ?_) work w).symm
  change Prod.map id (setWorld t) <$> (Prod.map id RegistrationNativeKemWorldUniform.mask <$>
      (PqxdhRecordLiftWorld.effects (.inl coin)).run w') = _
  rw [Functor.map_map]
  rfl

/-- Masked World coins and EnvEffects coins have the same masked outcome: the plain coins with the masked World. -/
theorem masked_coins {α : Type} (work : ProbComp α) (w : World n) :
    Prod.map id maskW <$> (simulateQ maskedCoin work).run w = (fun value => (value, maskW w)) <$> work := by
  let viewed : QueryImpl unifSpec (StateT (World n) ProbComp) := fun coin => StateT.mk fun x =>
    Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects (.inl coin)).run x
  have left := OracleComp.map_run_simulateQ_eq_of_query_map_eq maskedCoin viewed maskW (fun coin x => by
    change Prod.map id maskW <$> (Prod.map id RegistrationNativeKemWorldUniform.mask <$>
      (PqxdhRecordLiftWorld.effects (.inl coin)).run x) = Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects (.inl coin)).run (maskW x)
    rw [Functor.map_map, ← effects_input]
    congr 1) work w
  have right := OracleComp.map_run_simulateQ_eq_of_query_map_eq RegistrationWorldCoinCompiler.coin viewed maskW (fun coin x => by
    change Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects (.inl coin)).run x =
      Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects (.inl coin)).run (maskW x)
    exact effects_input _ x) work w
  rw [left, ← right, ← RegistrationWorldCoinCompiler.env_program]
  exact coins_mask work w

/-- The Beacon coin leaf satisfies the tail obligations. -/
theorem coin_step {α : Type} (work : ProbComp α) :
    TailStep (StateT.lift (coins (n := n) work) : StateT (Tail n mlSource KemSK P) (Env n) α)
      (simulateQ (fun coin => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.worldTail
        (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) (.inl coin)) work) := by
  have codex : ∀ t w, Prod.map id maskT <$> (simulateQ (fun coin =>
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.worldTail
        (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) (.inl coin)) work).run (setWorld t w) =
        (fun value => (value, maskT (setWorld t w))) <$> work := by
    intro t w
    rw [worldTail_coins, Functor.map_map]
    calc (Prod.map id maskT ∘ Prod.map id (setWorld t)) <$> (simulateQ maskedCoin work).run w
        = (fun r => (r.1, maskT (setWorld t r.2))) <$> (Prod.map id maskW <$> (simulateQ maskedCoin work).run w) := by
          rw [Functor.map_map]
          congr 1
          funext r
          exact congrArg (Prod.mk r.1) (maskT_setWorld t r.2).symm
      _ = _ := by
          rw [masked_coins, Functor.map_map]
          congr 1
          funext value
          exact congrArg (Prod.mk value) (maskT_setWorld t w)
  refine ⟨fun s => ?_, fun t => ?_, tailFree_lift _⟩
  · rcases s with ⟨t, w⟩
    rw [lift_local, local_tail_joint]
    change (fun v => (v.1, maskT (setWorld v.2 w))) <$> (work >>= fun a => pure (a, t)) = _
    rw [codex, map_bind]
    simp only [map_pure]
    rw [map_eq_bind_pure_comp]
    rfl
  · have middle : maskT (setWorld { t with world := { t.world with recordRequests := [] } } (maskW t.world.world.1)) =
        maskT (setWorld t t.world.world.1) := by
      simp only [maskT, maskLocal, setWorld, maskW_idem]
    exact (codex { t with world := { t.world with recordRequests := [] } } (maskW t.world.world.1)).trans
      ((congrArg (fun x => (fun value => (value, x)) <$> work) middle).trans (codex t t.world.world.1).symm)

/-! ## The Beacon agreement -/

section Beacon
variable {ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)

/-- Every Beacon Word primitive leaf satisfies the tail obligations. -/
theorem kernelBeacon_step (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    TailStep (n := n) (P := P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon setup selected pairs publicKey challenge
        exposed owner oneTime query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.kernelBeacon setup selected pairs publicKey challenge
        exposed owner oneTime query) := by
  rcases query with (other | (pool | key)) | root
  · exact coin_step _
  · exact tail_local_step _ (tailFree_map (fun t => t.provider)
      (fun provider => (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr (.inl pool))).run provider)
      (fun t provider => { t with provider := provider }) (fun _ _ => rfl) (fun _ _ _ => rfl))
  · cases exposed
    · dsimp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon,
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.kernelBeacon]
      rw [lift_local]
      exact tail_local_step _ (tailFree_lift _)
    · exact tail_local_step _ (tailFree_map (fun t => t.provider)
        (fun provider => (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
          (.inr (.inr key))).run provider)
        (fun t provider => { t with provider := provider }) (fun _ _ => rfl) (fun _ _ _ => rfl))
  · show TailStep (pure _) (pure _)
    rw [pure_local]
    exact tail_local_step _ (tailFree_pure _)

/-- The Beacon agreement interpreter (request log, then the Beacon Word primitive routing) satisfies the tail obligations. -/
theorem agreementBeacon_step (query : Old.Domain) :
    TailStep (n := n) (P := P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
        exposed owner oneTime query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey challenge
        exposed owner oneTime query) :=
  tailStep_pre (fun t => { t with world := { t.world with requests :=
      t.world.requests ++ RegistrationWorldAgreement.recorded query.1 } })
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _ _
    (tailStep_simulate _ _ (kernelBeacon_step setup selected pairs publicKey challenge exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query))

end Beacon

/-! ## Lifting through the tail lens -/

/-- A tail step of every agreement query lifts through the tail lens of the agreement driver to a step on the entry state. -/
theorem tail_lift_step (j : QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n)))
    (c : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp)) (steps : ∀ query, TailStep (j query) (c query))
    (query : Old.Domain) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld j query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld c query) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e, w⟩
    have joined : Prod.map id (maskJ ∘ joint) <$>
        (jointRun (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld j query)).run (e, w) =
        (fun r => (r.1, (leave tailLens e r.2, OracleSpec.QueryCache.ofFn e.entries))) <$>
          (Prod.map id (maskT ∘ fun s : Tail n mlSource KemSK P × World n => setWorld s.1 s.2) <$>
            (jointRunT (j query)).run (tail e, w)) := by
      rw [jointRun_run, jointRunT_run]
      change Prod.map id _ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects
        ((fun r => (r.1, leave tailLens e r.2)) <$> (j query).run (tail e))).run w) = _
      rw [simulateQ_map, StateT.run_map]
      simp only [Functor.map_map]
      rfl
    rw [joined, (steps query).commutes (tail e, w), codexRun_run]
    change _ = Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
      ((fun r => (r.1, leave tailLens (withWorld e w) r.2)) <$>
        OracleComp.liftComp ((c query).run (setWorld (tail e) w)) EntrySpec)).run (OracleSpec.QueryCache.ofFn e.entries))
    rw [simulateQ_map, StateT.run_map, lazy_lift]
    simp only [Functor.map_map]
    rfl
  · rintro ⟨e, cache⟩
    rw [codexRun_run, codexRun_run]
    change Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
        ((fun r => (r.1, leave tailLens (maskE e) r.2)) <$>
          OracleComp.liftComp ((c query).run (maskT (tail e))) EntrySpec)).run cache) =
      Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
        ((fun r => (r.1, leave tailLens e r.2)) <$> OracleComp.liftComp ((c query).run (tail e)) EntrySpec)).run cache)
    rw [simulateQ_map, simulateQ_map, StateT.run_map, StateT.run_map, lazy_lift, lazy_lift]
    have key := congrArg (fun distribution => (fun r => (r.1, (leave tailLens e r.2, cache))) <$> distribution)
      ((steps query).input (tail e))
    simp only [Functor.map_map] at key ⊢
    exact key
  · rintro ⟨e, w⟩ placed r reached
    have self := (steps query).free (tail e) (e.world.world.1, e.world.recordRequests)
    change (j query).run (tail e) = _ at self
    rw [jointRun_run] at reached
    change r ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects
      ((fun r => (r.1, leave tailLens e r.2)) <$> (j query).run (tail e))).run w) at reached
    rw [self, Functor.map_map, simulateQ_map, StateT.run_map, Functor.map_map, support_map] at reached
    obtain ⟨inner, _, rfl⟩ := reached
    exact placed

section BeaconLift
variable {ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)

/-- The Beacon agreement leaves of the entry and World-external Finish satisfy all three obligations. -/
theorem finish_old_step (query : Old.Domain) :
    Step (n := n) (P := P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
          exposed owner oneTime) query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementOld setup selected pairs publicKey challenge
        exposed owner oneTime query) :=
  tail_lift_step _ _ (agreementBeacon_step setup selected pairs publicKey challenge exposed owner oneTime) query

/-- The whole Finish agreement driver lift (presence leaf and Beacon agreement leaves) satisfies all three obligations. -/
theorem finishDriver_step (hmac : HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain) :
    Step (n := n) (P := P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey
            challenge exposed owner oneTime)) query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler setup.source hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey
            challenge exposed owner oneTime)) query) :=
  handler_step setup.source hmac _ _ (finish_old_step setup selected pairs publicKey challenge exposed owner oneTime) query

end BeaconLift

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.setWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.setWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskT

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskT_idem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskT_idem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskT_setWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskT_setWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskT_withOuterT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskT_withOuterT

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRunT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRunT

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRunT_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRunT_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.TailCommutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.TailCommutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.TailInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.TailInput

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.TailStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.TailStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tailStep_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tailStep_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tailStep_pre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tailStep_pre

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.local_tail_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.local_tail_joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tail_local_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tail_local_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.lift_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.lift_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.pure_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.pure_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskedCoin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskedCoin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.worldTail_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.worldTail_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.masked_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.masked_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.coin_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.coin_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.kernelBeacon_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.kernelBeacon_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.agreementBeacon_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.agreementBeacon_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tail_lift_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tail_lift_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finish_old_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finish_old_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finishDriver_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finishDriver_step
