-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocalFinish
/-! Per-leaf commutation of the quiet leaves (A-FA-16b, quiet part).

The quiet callbacks of the entry family (`EntryCallbacksQuiet`) and their World-external mirror (`WorldInterpreterQuiet`) run on the five quiet coordinates `EntryCallbacksQuiet.Core` (Local World, Beacon owners, parsed-Accept counter, platform, KEM provider) inside the entry state (`entryZoom`). This module proves `Step` (`LaterDisclosureWorldCommuteLocalCore`) for the entry-state lifts of their leaves:

* the World leaf `worldCore` for every EnvEffects request (coins, public hash, owner and installation capabilities): on the Codex side the actual record-World effect followed by the native uniform-accounting mask on the record World, on the joint side the EnvEffects request itself, answered by the shared World (`quietWorld_step`);
* the World-free leaves (`quietLocal_step`, for every quiet-coordinate coin computation that does not touch the record World and the record-request journal, `CoreFree`): the early KEM provider (`providerCore`), the platform writer (`writerCore`), the unreachable decapsulation and encapsulation stubs, and the Server-role primitive service `primitiveCore`, whose Codex form additionally applies the native uniform-accounting mask (absorbed by the analysis view, `step_codex_congr`);
* the Beacon frontend leaf interpreters `trustedCore` and `bundleCore` (all their queries), which are the leaf handlers of the Beacon create and Init bundle frontend programs;
* the whole quiet low callbacks that are single leaves: the low coin, the public HMAC (pure) and the public hash (`quiet_step`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet (Core entryCore entryPut)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env worldOf withWorld placeholder liftLocal coins)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-! ## Quiet-coordinate frame -/

/-- Replace the record World and the record-request journal of the quiet coordinates. -/
def withOuterC (c : Core n mlSource KemSK P) (o : TailOuter n) : Core n mlSource KemSK P :=
  { c with world := { c.world with world := (o.1, c.world.world.2), recordRequests := o.2 } }

/-- A quiet-coordinate computation (in any monad) that neither reads nor writes the record World and the record-request journal. -/
def CoreFree {m : Type → Type} [Monad m] {α : Type} (work : StateT (Core n mlSource KemSK P) m α) : Prop :=
  ∀ c o, work.run (withOuterC c o) = (fun r => (r.1, withOuterC r.2 o)) <$> work.run c

/-- A quiet-coordinate leaf of the mapped shape is World-free when its read and write-back avoid the outer coordinates. -/
theorem coreFree_map {α β γ : Type} (get : Core n mlSource KemSK P → β) (work : β → ProbComp (α × γ))
    (update : Core n mlSource KemSK P → γ → Core n mlSource KemSK P)
    (kept : ∀ c o, get (withOuterC c o) = get c) (written : ∀ c o value, update (withOuterC c o) value = withOuterC (update c value) o) :
    CoreFree (fun c => (fun r => (r.1, update c r.2)) <$> work (get c)) := by
  intro c o
  change (fun r => (r.1, update (withOuterC c o) r.2)) <$> work (get (withOuterC c o)) =
    (fun r => (r.1, withOuterC r.2 o)) <$> ((fun r => (r.1, update c r.2)) <$> work (get c))
  rw [kept, Functor.map_map]
  congr 1
  funext r
  rw [written]

/-- A pure quiet-coordinate leaf that keeps the state is World-free. -/
theorem coreFree_pure {α : Type} (value : α) :
    CoreFree (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) (pure value : StateT _ ProbComp α) := by
  intro c o
  simp only [StateT.run_pure, map_pure]

/-- A World-free quiet-coordinate computation is World-free in the entry state. -/
theorem entryZoom_free {α : Type} (work : StateT (Core n mlSource KemSK P) ProbComp α) (free : CoreFree work) :
    OuterFree (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom work) := by
  intro e o
  change (fun r => (r.1, entryPut (withOuter e o) r.2)) <$> work.run (withOuterC (entryCore e) (o.1, o.2.1)) =
    (fun r => (r.1, withOuter r.2 o)) <$> ((fun r => (r.1, entryPut e r.2)) <$> work.run (entryCore e))
  rw [free, Functor.map_map, Functor.map_map]
  rfl

/-- The World-external entry zoom of a lifted quiet-coordinate computation is the lift of its entry zoom. -/
theorem entryZoom_local {α : Type} (work : StateT (Core n mlSource KemSK P) ProbComp α) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (liftLocal (n := n) work) =
      liftLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom work) := by
  funext e
  exact (simulateQ_map _ _ _).symm

/-- A World-free quiet-coordinate leaf satisfies all three obligations in the entry state. -/
theorem quietLocal_step {α : Type} (work : StateT (Core n mlSource KemSK P) ProbComp α) (free : CoreFree work) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (liftLocal (n := n) work))
      (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom work)) := by
  rw [entryZoom_local]
  exact local_step _ (entryZoom_free work free)

/-- A step transfers to a Codex computation with the same masked flattened outcome. -/
theorem step_codex_congr {α : Type} (j : StateT (State n mlSource KemSK P) (Env n) α)
    (c c' : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α) (step : Step j c)
    (same : ∀ x, Prod.map id maskJ <$> (codexRun c').run x = Prod.map id maskJ <$> (codexRun c).run x) : Step j c' :=
  ⟨fun s => (step.commutes s).trans (same (joint s)).symm,
    fun x => (same (maskJ x)).trans ((step.input x).trans (same x).symm), step.placed⟩

/-- The native uniform-accounting mask on the record World is absorbed by the analysis view. -/
theorem maskE_quiet (e : State n mlSource KemSK P) :
    maskE { e with world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal e.world } = maskE e := by
  simp only [maskE, maskLocal, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal, maskW_mask]

/-! ## The World leaf -/

private theorem codex_world_run (query : (EnvEffects n).Domain) (e : State n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.worldCore query)).run e =
      (fun r => (r.1, { withWorld e r.2 with world :=
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal (withWorld e r.2).world })) <$>
        (PqxdhRecordLiftWorld.effects query).run e.world.world.1 := by
  change (fun result => (result.1, entryPut e result.2)) <$> ((fun result => (result.1, { entryCore e with world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal { (entryCore e).world with world := (result.2, (entryCore e).world.world.2) } })) <$> (PqxdhRecordLiftWorld.effects query).run (entryCore e).world.world.1) = _
  rw [Functor.map_map]
  rfl

/-- Every World effect leaf satisfies all three obligations: the Codex side runs the actual effect on the record World of the entry state and masks the uniform counter, the joint side issues the EnvEffects request to the shared World. -/
theorem quietWorld_step (query : (EnvEffects n).Domain) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (mlSource := mlSource) (KemSK := KemSK) (P := P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore query))
      (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.worldCore query))) := by
  have codex : ∀ (e : State n mlSource KemSK P) (cache : EntryCache),
      Prod.map id maskJ <$> (codexRun (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.worldCore query)))).run (e, cache) =
        (fun r => (r.1, (maskE (withWorld e r.2), cache))) <$> (PqxdhRecordLiftWorld.effects query).run e.world.world.1 := by
    intro e cache
    rw [codexRun_run, codexLocal_run, lazy_lift, codex_world_run]
    simp only [Functor.map_map]
    rfl
  have viewed : ∀ (e : State n mlSource KemSK P) (cache : EntryCache) (w : World n),
      (fun r => (r.1, (maskE (withWorld e r.2), cache))) <$> (PqxdhRecordLiftWorld.effects query).run w =
        (fun r => (r.1, (maskE (withWorld e r.2), cache))) <$> (Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects query).run w) := by
    intro e cache w
    rw [Functor.map_map]
    congr 1
    funext r
    exact congrArg (fun x => (r.1, (x, cache))) (maskE_withWorld e r.2).symm
  refine ⟨fun s => ?_, fun x => ?_, fun s placed r reached => ?_⟩
  · rcases s with ⟨e, w⟩
    rw [jointRun_run]
    change Prod.map id (maskJ ∘ joint) <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects
      ((fun r => (r.1, entryPut e r.2)) <$> (((EnvEffects n).query query : Env n _) >>= fun reply => pure (reply, entryCore e)))).run w) =
        Prod.map id maskJ <$> (codexRun _).run (withWorld e w, OracleSpec.QueryCache.ofFn e.entries)
    rw [codex]
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, map_bind, map_pure]
    rw [map_eq_bind_pure_comp]
    rfl
  · rcases x with ⟨e, cache⟩
    change Prod.map id maskJ <$> (codexRun _).run (maskE e, cache) = Prod.map id maskJ <$> (codexRun _).run (e, cache)
    rw [codex, codex, viewed, viewed, effects_input query e.world.world.1]
    rfl
  · rcases s with ⟨e, w⟩
    rw [jointRun_run] at reached
    change r ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects
      ((fun r => (r.1, entryPut e r.2)) <$> (((EnvEffects n).query query : Env n _) >>= fun reply => pure (reply, entryCore e)))).run w) at reached
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, map_bind, map_pure] at reached
    rw [support_bind] at reached
    simp only [Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at reached
    obtain ⟨inner, _, rfl⟩ := reached
    exact placed

/-! ## Concrete quiet leaves -/

section Concrete
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

private theorem codex_primitive_run (query : RegistrationNativeKemInterface.OtherSpec.Domain) (e : State n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.primitiveCore setup checks representation created
        query)).run e =
      (fun r => (r.1, { e with world :=
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal { e.world with auxiliary := r.2 } })) <$>
        (RegistrationNativeKemBackend.serverOther setup checks representation created.seed query).run e.world.auxiliary := by
  change (fun result => (result.1, entryPut e result.2)) <$> ((fun result => (result.1, { entryCore e with world := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.maskLocal { (entryCore e).world with auxiliary := result.2 } })) <$> (RegistrationNativeKemBackend.serverOther setup checks representation created.seed query).run (entryCore e).world.auxiliary) = _
  rw [Functor.map_map]
  rfl

private theorem plain_run (query : RegistrationNativeKemInterface.OtherSpec.Domain) (e : State n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
      (fun c : Core n mlSource KemSK P => (fun result => (result.1, { c with world := { c.world with auxiliary := result.2 } })) <$>
        (RegistrationNativeKemBackend.serverOther setup checks representation created.seed query).run c.world.auxiliary)).run e =
      (fun r => (r.1, { e with world := { e.world with auxiliary := r.2 } })) <$>
        (RegistrationNativeKemBackend.serverOther setup checks representation created.seed query).run e.world.auxiliary := by
  change (fun result => (result.1, entryPut e result.2)) <$> ((fun result => (result.1, { entryCore e with world := { (entryCore e).world with auxiliary := result.2 } })) <$> (RegistrationNativeKemBackend.serverOther setup checks representation created.seed query).run (entryCore e).world.auxiliary) = _
  rw [Functor.map_map]
  rfl

/-- The Server-role primitive leaf (native conversion, generation and DH on the role backend) satisfies all three obligations; the Codex uniform-accounting mask is absorbed by the analysis view. -/
theorem primitive_step (query : RegistrationNativeKemInterface.OtherSpec.Domain) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (mlSource := mlSource) (P := P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.primitiveCore (n := n) setup checks representation created
          query))
      (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.primitiveCore setup checks representation created
          query))) := by
  let plain : StateT (Core n mlSource KemSK P) ProbComp (RegistrationNativeKemInterface.OtherSpec.Range query) := fun c =>
    (fun result => (result.1, { c with world := { c.world with auxiliary := result.2 } })) <$>
      (RegistrationNativeKemBackend.serverOther setup checks representation created.seed query).run c.world.auxiliary
  have joint_form : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.primitiveCore (n := n) (mlSource := mlSource)
      (P := P) setup checks representation created query = liftLocal plain := by
    funext c
    exact (simulateQ_map _ _ _).symm
  rw [joint_form]
  refine step_codex_congr _ _ _ (quietLocal_step plain (coreFree_map (fun c => c.world.auxiliary)
    (fun auxiliary => (RegistrationNativeKemBackend.serverOther setup checks representation created.seed query).run auxiliary)
    (fun c auxiliary => { c with world := { c.world with auxiliary := auxiliary } }) (fun _ _ => rfl) (fun _ _ _ => rfl))) ?_
  rintro ⟨e, cache⟩
  rw [codexRun_run, codexRun_run, codexLocal_run, codexLocal_run, lazy_lift, lazy_lift, codex_primitive_run, plain_run]
  simp only [Functor.map_map]
  rfl

/-- The early KEM provider leaf satisfies all three obligations. -/
theorem provider_step (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (mlSource := mlSource) (P := P)
        (liftLocal (n := n) (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.providerCore setup selected pairs
          publicKey challenge query)))
      (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.providerCore setup selected pairs publicKey challenge
          query))) :=
  quietLocal_step _ (coreFree_map (fun c => c.provider)
    (fun provider => (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge query).run
      provider)
    (fun c provider => { c with provider := provider }) (fun _ _ => rfl) (fun _ _ _ => rfl))

/-- A pure quiet-coordinate leaf satisfies all three obligations. -/
theorem quietPure_step {α : Type} (value : α) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (n := n) (mlSource := mlSource) (KemSK := KemSK)
        (P := P) (pure value))
      (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom (pure value))) := by
  have local_form : (pure value : StateT (Core n mlSource KemSK P) (Env n) α) = liftLocal (pure value) := by
    funext c
    rfl
  rw [local_form]
  exact quietLocal_step _ (coreFree_pure value)

/-- Every query of the Beacon frontend leaf interpreter satisfies all three obligations. -/
theorem trusted_step (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (mlSource := mlSource) (P := P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore setup checks representation created selected
          pairs publicKey challenge query))
      (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.trustedCore setup checks representation created
          selected pairs publicKey challenge query))) := by
  rcases query with world | (other | (pool | encaps))
  · exact quietWorld_step world
  · exact primitive_step setup checks representation created other
  · cases pool with
    | create => exact provider_step setup selected pairs publicKey challenge (.inr (.inl .create))
    | reveal handle => exact provider_step setup selected pairs publicKey challenge (.inr (.inl (.reveal handle)))
    | decapsulate handle ciphertext => exact quietPure_step none
  · exact quietPure_step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.zeroCiphertext,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.zeroSecret)

variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The platform writer leaf satisfies all three obligations. -/
theorem writer_step (query : (AdapterRegistrationWriterRequestMonad.Spec E).Domain) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (n := n) (mlSource := mlSource) (KemSK := KemSK)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.writerCore writer query))
      (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.writerCore writer query))) := by
  have joint_form : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.writerCore (n := n) (mlSource := mlSource)
      (KemSK := KemSK) writer query =
        liftLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.writerCore writer query) := by
    funext c
    exact (simulateQ_map _ _ _).symm
  rw [joint_form]
  exact quietLocal_step _ (coreFree_map (fun c => c.platform) (fun platform => (writer query).run platform)
    (fun c platform => { c with platform := platform }) (fun _ _ => rfl) (fun _ _ _ => rfl))

/-- Every query of the Init bundle leaf interpreter satisfies all three obligations. -/
theorem bundle_step (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom (mlSource := mlSource) (P := P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore setup checks representation created selected
          pairs publicKey challenge writer query))
      (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.entryZoom
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.bundleCore setup checks representation created
          selected pairs publicKey challenge writer query))) := by
  rcases query with trusted | written
  · exact trusted_step setup checks representation created selected pairs publicKey challenge trusted
  · exact writer_step writer written

section Single
variable (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- The quiet low coin callback satisfies all three obligations. -/
theorem quiet_coin_step (coin : unifSpec.Domain) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet (n := n) (mlSource := mlSource) setup checks
        representation created selected pairs publicKey challenge writer (.inl (.inl coin)) trivial)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet setup checks representation created selected
        pairs publicKey challenge wire route reserveFrame writer (.inl (.inl coin)) trivial) :=
  quietWorld_step (.inl coin)

/-- The quiet public HMAC callback satisfies all three obligations. -/
theorem quiet_hmac_step (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet (n := n) (mlSource := mlSource) setup checks
        representation created selected pairs publicKey challenge writer (.inl (.inr (.hmac key message))) trivial)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet setup checks representation created selected
        pairs publicKey challenge wire route reserveFrame writer (.inl (.inr (.hmac key message))) trivial) :=
  quietPure_step (setup.hmac.eval key message)

/-- The quiet public hash callback satisfies all three obligations. -/
theorem quiet_hash_step (bytes : Pqxdh.Bytes) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet (n := n) (mlSource := mlSource) setup checks
        representation created selected pairs publicKey challenge writer (.inl (.inr (.hash bytes))) trivial)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.quiet setup checks representation created selected
        pairs publicKey challenge wire route reserveFrame writer (.inl (.inr (.hash bytes))) trivial) :=
  quietWorld_step (.inr (.hash bytes))

end Single

end Concrete

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.withOuterC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.withOuterC

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.CoreFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.CoreFree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.coreFree_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.coreFree_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.coreFree_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.coreFree_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.entryZoom_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.entryZoom_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.entryZoom_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.entryZoom_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quietLocal_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quietLocal_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.step_codex_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.step_codex_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quietWorld_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quietWorld_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.primitive_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.primitive_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.provider_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.provider_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quietPure_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quietPure_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.trusted_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.trusted_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.writer_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.writer_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.bundle_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.bundle_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quiet_coin_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quiet_coin_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quiet_hmac_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quiet_hmac_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quiet_hash_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.quiet_hash_step
