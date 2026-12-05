-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteAuthFront
/-! Route A' A'2b of the archival later-disclosure middle hop: per-leaf commutation for the Init authentication leaf and the Beacon frontend (response digest R, transcript digest T, first-record opening and installation) leaves.

A-FA-16b proved the per-leaf obligations `Step j c` (commutation under the analysis view `maskJ ∘ joint`, Codex input congruence, placement) for every World-free leaf of the two callback families (the entry family `LaterDisclosureEntryCallbacks.family`, the Codex side, and its World-external mirror `LaterDisclosureWorldInterpreter.family`, the joint side), leaving the World-touching leaves of Accept and Finish. This module proves them:

* `authEnv_world`: the World-external Init authentication `authEnv` (the extracted authentication controller with the transcript hash as an EnvEffects `.hash` query), interpreted by the shared World, is exactly the World-internal `RegistrationWorldAuthentication.begin`; `auth_step` is the Accept leaf `.inr (.authenticate pin packet)` (Init digest under the stored pin and the three attached Ed25519 checks; no Beacon ML verification at dc5);
* `prefix_step`: the Finish prefix `.inl ()`, whose frontend program issues the Beacon response digest R and transcript digest T as `.hash` effects and the abort as `.advanceOwner`;
* `post_step`: the Finish post `.inr (owner, oneTime, .inr ready)` of the known World client (installation kernel not rerouted), whose frontend program opens the first record from the entry and issues `.installBeacon`;
* `accept_step` and `finish_step`: every leaf of the Accept handler and of the known Finish handler, combining these with A-FA-16b's `accept_local` and `finish_local`; `acceptCallback_step` and `finishCallback_step`: the whole typed Accept and Finish callbacks of the entry family (including their native uniform-accounting projection) against the World-external callbacks, by `simulate_step`;
* `auth_commute`, `auth_placed`, `beaconHash_commute`, `beaconHash_placed`: the same leaves on the environment state of the World client.

The Server pin is pure at dc5 and is covered by A-FA-16b; the Init bundle digest is a `.hash` leaf of the trusted Beacon interpreter, covered by A-FA-16b's `trusted_step` (its frontend wrapper is A-FA-16f's normal form). The post is stated for the known client: the hidden client differs exactly at the installation kernel reference (`WorldInterpreterLeaves.route`), which is the kernel site of A-FA-19. No probability bound, cryptographic assumption or execution premise is used; the only state premise of the environment forms is the placement invariant `Placed`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens)
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env EA Placed zoom liftLocal coins withWorld worldOf
  placeholder)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

section Auth
variable {ι : Type} {base : OracleSpec ι} {Reader Response : Type}

/-- The World-external Init authentication interpreted by the shared World is the World-internal `RegistrationWorldAuthentication.begin`: its only World leaf is the transcript hash, on which the World handler is the World effect. -/
theorem authEnv_world (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (verify : MldsaTranscriptAuth.Verify) (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (w : World n) :
    (simulateQ PqxdhRecordLiftWorld.effects
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv (n := n) setup.source.crypto verify pin packet)).run w =
      (RegistrationWorldAuthentication.begin setup codec route verify pin packet).run w := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv RegistrationWorldAuthentication.begin
    RegistrationWorldAuthentication.program
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 2
  funext query
  cases query with
  | hash request =>
    simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authCallbacks,
      RegistrationWorldAuthentication.callbacks, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      PqxdhRecordLiftWorld.handler]
    rfl
  | mldsa request => rfl
  | ed25519 request => rfl

end Auth

/-! ## Lens -/

open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec leave)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State Entries)

/-- A frontend step on the tail, possibly depending on the entry table, lifts through the tail lens to a step on the entry state. -/
theorem lens_step {α : Type} (J : Entries → StateT (Tail n mlSource KemSK P) (Env n) α)
    (C : Entries → StateT (Tail n mlSource KemSK P) ProbComp α) (steps : ∀ entries, FrontStep (J entries) (C entries)) :
    Step (fun before : State n mlSource KemSK P => (fun r => (r.1, leave tailLens before r.2)) <$> (J before.entries).run (tail before))
      (fun before : State n mlSource KemSK P => (fun r => (r.1, leave tailLens before r.2)) <$>
        OracleComp.liftComp ((C before.entries).run (tail before)) EntrySpec) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e, w⟩
    have joined : Prod.map id (maskJ ∘ joint) <$>
        (jointRun (fun before : State n mlSource KemSK P => (fun r => (r.1, leave tailLens before r.2)) <$>
          (J before.entries).run (tail before))).run (e, w) =
        (fun r => (r.1, (leave tailLens e r.2, OracleSpec.QueryCache.ofFn e.entries))) <$>
          (Prod.map id (maskT ∘ fun s : Tail n mlSource KemSK P × World n => setWorld s.1 s.2) <$>
            (jointRunT (J e.entries)).run (tail e, w)) := by
      rw [jointRun_run, jointRunT_run]
      change Prod.map id _ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects
        ((fun r => (r.1, leave tailLens e r.2)) <$> (J e.entries).run (tail e))).run w) = _
      rw [simulateQ_map, StateT.run_map]
      simp only [Functor.map_map]
      rfl
    rw [joined, (steps e.entries).commutes (tail e, w), codexRun_run]
    change _ = Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
      ((fun r => (r.1, leave tailLens (withWorld e w) r.2)) <$>
        OracleComp.liftComp ((C e.entries).run (setWorld (tail e) w)) EntrySpec)).run (OracleSpec.QueryCache.ofFn e.entries))
    rw [simulateQ_map, StateT.run_map, lazy_lift]
    simp only [Functor.map_map]
    rfl
  · rintro ⟨e, cache⟩
    rw [codexRun_run, codexRun_run]
    change Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
        ((fun r => (r.1, leave tailLens (maskE e) r.2)) <$>
          OracleComp.liftComp ((C e.entries).run (maskT (tail e))) EntrySpec)).run cache) =
      Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
        ((fun r => (r.1, leave tailLens e r.2)) <$> OracleComp.liftComp ((C e.entries).run (tail e)) EntrySpec)).run cache)
    rw [simulateQ_map, simulateQ_map, StateT.run_map, StateT.run_map, lazy_lift, lazy_lift]
    have key := congrArg (fun distribution => (fun r => (r.1, (leave tailLens e r.2, cache))) <$> distribution)
      ((steps e.entries).input (tail e))
    simp only [Functor.map_map] at key ⊢
    exact key
  · rintro ⟨e, w⟩ placed r reached
    rw [jointRun_run] at reached
    change r ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects
      ((fun r => (r.1, leave tailLens e r.2)) <$> (J e.entries).run (tail e))).run w) at reached
    rw [simulateQ_map, StateT.run_map, Functor.map_map, support_map] at reached
    obtain ⟨inner, inside, rfl⟩ := reached
    have kept := (steps e.entries).keeps (tail e, w) (inner.1.1, (inner.1.2, inner.2)) (by
      rw [jointRunT_run, support_map]
      exact ⟨inner, inside, rfl⟩)
    exact kept.trans placed

/-! ## Accept authentication -/

section Auth
variable {ι : Type} {base : OracleSpec ι} {Reader Response : Type}
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
attribute [local irreducible] RegistrationAuthenticationExecutor.execute registration.begin_init_authentication

/-- The World-internal Init authentication is input-congruent for the analysis view of the record World. -/
theorem begin_input (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (verify : MldsaTranscriptAuth.Verify) (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) (w : World n) :
    Prod.map id maskW <$> (RegistrationWorldAuthentication.begin setup codec route verify pin packet).run (maskW w) =
      Prod.map id maskW <$> (RegistrationWorldAuthentication.begin setup codec route verify pin packet).run w := by
  rw [← authEnv_world setup codec route verify pin packet, ← authEnv_world setup codec route verify pin packet]
  exact effects_program_input _ w

/-- A leaf whose joint form is a World-only EnvEffects program returning the unchanged entry state keeps the placeholder. -/
theorem world_placed {α : Type} (Wj : Env n α) :
    KeepsPlaced (fun e : State n mlSource KemSK P => (fun result => (result, e)) <$> Wj) := by
  rintro ⟨e, w⟩ placed r reached
  rw [jointRun_run] at reached
  change r ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects
    ((fun result => (result, e)) <$> Wj)).run w) at reached
  rw [simulateQ_map, StateT.run_map, Functor.map_map, support_map] at reached
  obtain ⟨inner, _, rfl⟩ := reached
  exact placed

/-- A leaf whose joint form is a World-only EnvEffects program and whose Codex form runs the corresponding World-internal program on the record World coordinate satisfies all three obligations. -/
theorem world_step {α : Type} (Wj : Env n α) (V : StateT (RegistrationServerRootCompiler.Local n) ProbComp α)
    (W : StateT (World n) ProbComp α) (same : ∀ w, (simulateQ PqxdhRecordLiftWorld.effects Wj).run w = W.run w)
    (onLocal : ∀ l, V.run l = (fun r => (r.1, { l with world := (r.2, l.world.2) })) <$> W.run l.world.1)
    (input : ∀ w, Prod.map id maskW <$> W.run (maskW w) = Prod.map id maskW <$> W.run w) :
    Step (fun e : State n mlSource KemSK P => (fun result => (result, e)) <$> Wj)
      (fun e : State n mlSource KemSK P => (fun result => (result.1, { e with world := result.2 })) <$>
        OracleComp.liftComp (V.run e.world) EntrySpec) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e, w⟩
    rw [jointRun_run, codexRun_run]
    change Prod.map id (maskJ ∘ joint) <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects
        ((fun result => (result, e)) <$> Wj)).run w) =
      Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
        ((fun result => (result.1, { withWorld e w with world := result.2 })) <$> OracleComp.liftComp
          (V.run (withWorld e w).world) EntrySpec)).run (OracleSpec.QueryCache.ofFn e.entries))
    rw [simulateQ_map, StateT.run_map, same, simulateQ_map, StateT.run_map, lazy_lift, onLocal]
    simp only [Functor.map_map]
    rfl
  · rintro ⟨e, cache⟩
    rw [codexRun_run, codexRun_run]
    change Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
        ((fun result => (result.1, { maskE e with world := result.2 })) <$> OracleComp.liftComp
          (V.run (maskE e).world) EntrySpec)).run cache) =
      Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
        ((fun result => (result.1, { e with world := result.2 })) <$> OracleComp.liftComp (V.run e.world) EntrySpec)).run cache)
    rw [simulateQ_map, simulateQ_map, StateT.run_map, StateT.run_map, lazy_lift, lazy_lift, onLocal, onLocal]
    simp only [Functor.map_map]
    let G : α × World n → α × (State n mlSource KemSK P × EntryCache) := fun x => (x.1, (maskE (withWorld e x.2), cache))
    have viewed : ∀ work : ProbComp (α × World n), G <$> work = G <$> (Prod.map id maskW <$> work) := by
      intro work
      rw [Functor.map_map]
      congr 1
      funext x
      exact congrArg (fun state => (x.1, (state, cache))) (maskE_withWorld e x.2).symm
    show G <$> W.run (maskW e.world.world.1) = G <$> W.run e.world.world.1
    rw [viewed, input, ← viewed]
  · exact world_placed Wj

/-- The Init authentication leaf of the Accept handler satisfies all three obligations (commutation, Codex input congruence, placement), for every agreement interpreter. -/
theorem auth_step (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (oldJ : QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n))) (oldC : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler source hmac oldJ setup.source.crypto verify
        reserveRegistration (.inr (.authenticate pin packet)))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler source hmac oldC setup codec route verify
        reserveRegistration (.inr (.authenticate pin packet))) :=
  world_step _ _ _ (authEnv_world setup codec route verify pin packet)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.authenticate_run setup codec route verify pin packet)
    (begin_input setup codec route verify pin packet)

end Auth

/-! ## Finish prefix and post -/

section Finish
variable {ι : Type} {base : OracleSpec ι}
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeSecretWord (Key)

/-- In known mode the installation slot of a completed Beacon reference is none. -/
theorem readySlot_known (e : State n mlSource KemSK P) (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) e ready = none := by
  cases ready with
  | ok value => cases value <;> rfl
  | fail _ => rfl
  | div => rfl

/-- The Finish prefix query `.inl ()` (owner lookup, InitSent to Aborted, response digest R, pinned Server ML-DSA verification, transcript digest T, literal abort on rejection) satisfies all three obligations, for every slot choice and agreement interpreter. -/
theorem prefix_step (hide : State n mlSource KemSK P → Key → Option (Slot n)) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (oldJ : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n)))
    (oldC : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (packet : Option registration.ResponsePacket) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler hide hmac oldJ setup wire index packet (.inl ()))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finishHandler hmac oldC setup wire index packet (.inl ())) :=
  lens_step (fun _ => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail setup index packet)
    (fun _ => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.prepareTail setup index packet)
    (fun _ => prepare_front setup index packet)

/-- The Finish post query (first-record opening from the 108-byte entry of the completed reference, settlement, abort or Beacon installation) of the known World client satisfies all three obligations. -/
theorem post_step (hmac : PqxdhSecretInputKdf.HmacSha512)
    (oldJ : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n)))
    (oldC : Owner mlSource → PqxdhJointGapDh.ScalarBytes → QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (packet : Option registration.ResponsePacket) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) hmac oldJ setup wire index packet
        (.inr (owner, oneTime, .inr ready)))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finishHandler hmac oldC setup wire index packet
        (.inr (owner, oneTime, .inr ready))) := by
  have known : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) hmac oldJ setup wire index packet
      (.inr (owner, oneTime, .inr ready)) = fun before : State n mlSource KemSK P =>
        (fun result => (result.1, leave tailLens before result.2)) <$>
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail none setup wire index owner ready
            (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source hmac before.entries ready)).run
            (tail before) := by
    funext before
    change (fun result => (result.1, leave tailLens before result.2)) <$>
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.readySlot
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) before ready) setup wire index owner ready
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source hmac before.entries ready)).run
        (tail before) = _
    rw [readySlot_known]
  rw [known]
  exact lens_step
    (fun entries => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail none setup wire index owner ready
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source hmac entries ready))
    (fun entries => RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.postTail setup wire index owner ready
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.outputOf setup.source hmac entries ready))
    (fun entries => post_front setup wire index owner ready _)

end Finish

section Combined
variable {ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)

/-- Every leaf of the Accept handler of the two families, including Init authentication, satisfies all three obligations. -/
theorem accept_step (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveRegistration : StateT P ProbComp Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec).Domain) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler (n := n) (mlSource := mlSource)
        setup.source setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation created.seed
          selected pairs publicKey challenge exposed)
        setup.source.crypto mlSource.verify reserveRegistration query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler setup.source setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks representation created.seed
          selected pairs publicKey challenge exposed)
        setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route
        mlSource.verify reserveRegistration query) := by
  rcases query with driver | side
  · exact accept_local setup checks representation created selected pairs publicKey challenge exposed wire route reserveRegistration
      (.inl driver) trivial
  · cases side with
    | authenticate pin packet =>
      exact auth_step setup _ route mlSource.verify reserveRegistration setup.source setup.hmac _ _ pin packet
    | view =>
      exact accept_local setup checks representation created selected pairs publicKey challenge exposed wire route
        reserveRegistration (.inr .view) trivial
    | tick =>
      exact accept_local setup checks representation created selected pairs publicKey challenge exposed wire route
        reserveRegistration (.inr .tick) trivial
    | pin =>
      exact accept_local setup checks representation created selected pairs publicKey challenge exposed wire route
        reserveRegistration (.inr .pin) trivial
    | reserve =>
      exact accept_local setup checks representation created selected pairs publicKey challenge exposed wire route
        reserveRegistration (.inr .reserve) trivial

/-- Every query of the Finish handler of the known World client and of the entry family (prefix, presence and Beacon agreement leaves, post) satisfies all three obligations. -/
theorem finish_step (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler (n := n) (P := P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
          exposed) setup wire index packet query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finishHandler setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey challenge
          exposed) setup wire index packet query) := by
  rcases query with ⟨⟩ | ⟨owner, oneTime, driver | ready⟩
  · exact prefix_step _ _ _ _ setup wire index packet
  · exact finish_local setup selected pairs publicKey challenge exposed _ wire index packet owner oneTime driver
  · exact post_step _ _ _ setup wire index packet owner oneTime ready

/-- The native uniform-accounting projection `EntryCallbacks.maskEntry` applied after a Codex computation is absorbed by the analysis view. -/
theorem entry_congr {α : Type} (j : StateT (State n mlSource KemSK P) (Env n) α)
    (c : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α) (step : Step j c) :
    Step j (fun before => (fun result => (result.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.maskEntry
      result.2)) <$> c.run before) := by
  refine step_codex_congr j c _ step (fun x => ?_)
  rw [codexRun_run, codexRun_run]
  change Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
    ((fun result => (result.1, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.maskEntry result.2)) <$>
      c.run x.1)).run x.2) = _
  rw [simulateQ_map, StateT.run_map]
  simp only [Functor.map_map]
  congr 1

/-- The whole Accept callback: the World-external Accept of the World client and the typed entry Accept callback of `EntryCallbacks.family` satisfy all three obligations. -/
theorem acceptCallback_step (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveRegistration : StateT P ProbComp Bool) (packet : registration.InitPacket) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept (n := n) (mlSource := mlSource)
        setup.source setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation created.seed
          selected pairs publicKey challenge exposed)
        setup.source.crypto mlSource.verify reserveRegistration packet)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.acceptCallback setup checks representation created selected
        pairs publicKey challenge wire route reserveRegistration exposed packet) :=
  entry_congr _ _ (simulate_step _ _ (accept_step setup checks representation created selected pairs publicKey challenge exposed
    wire route reserveRegistration) _)

/-- The whole Finish callback: the World-external Finish of the known World client and the typed entry Finish callback of `EntryCallbacks.family` satisfy all three obligations. -/
theorem finishCallback_step (owner : Nat) (packet : Option registration.ResponsePacket) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finish (n := n) (mlSource := mlSource) (P := P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
          exposed) setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner packet)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.finishCallback setup selected pairs publicKey challenge
        exposed owner packet) :=
  entry_congr _ _ (simulate_step _ _ (finish_step setup selected pairs publicKey challenge exposed _ owner packet) _)

end Combined
/-! ## Environment-state forms -/

section Environment
variable {ι : Type} {base : OracleSpec ι}
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)

/-- Commutation of the Init authentication leaf on the environment state of the World client. -/
theorem auth_commute (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveRegistration : StateT P ProbComp Bool) (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (s : JointA n mlSource KemSK P) :
    Prod.map id (maskJ ∘ jointA) <$> (jointRunA (zoom (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler
        setup.source setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation created.seed
          selected pairs publicKey challenge exposed)
        setup.source.crypto mlSource.verify reserveRegistration (.inr (.authenticate pin packet))))).run s =
      Prod.map id maskJ <$> (codexRun (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler setup.source
        setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks representation created.seed
          selected pairs publicKey challenge exposed)
        setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route
        mlSource.verify reserveRegistration (.inr (.authenticate pin packet)))).run (jointA s) :=
  query_commute _ _ (accept_step setup checks representation created selected pairs publicKey challenge exposed wire route
    reserveRegistration (.inr (.authenticate pin packet))) s

/-- Placement of the Init authentication leaf on the environment state of the World client. -/
theorem auth_placed (reserveRegistration : StateT P ProbComp Bool) (pin : session.ServerAuthenticationPin)
    (packet : registration.InitPacket) (s : JointA n mlSource KemSK P) (placed : Placed s.1) :
    ∀ r ∈ support ((jointRunA (zoom (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler
        setup.source setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation created.seed
          selected pairs publicKey challenge exposed)
        setup.source.crypto mlSource.verify reserveRegistration (.inr (.authenticate pin packet))))).run s), Placed r.2.1 :=
  placed_zoom _ (world_placed _) s placed

/-- Commutation of every Finish leaf of the known World client (in particular the prefix with the Beacon response digest R and transcript digest T, and the post with the first-record opening and installation) on the environment state. -/
theorem beaconHash_commute (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain)
    (s : JointA n mlSource KemSK P) :
    Prod.map id (maskJ ∘ jointA) <$> (jointRunA (zoom (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
          exposed) setup wire index packet query))).run s =
      Prod.map id maskJ <$> (codexRun (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.finishHandler setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.agreementTail setup selected pairs publicKey challenge
          exposed) setup wire index packet query)).run (jointA s) :=
  query_commute _ _ (finish_step setup selected pairs publicKey challenge exposed wire index packet query) s

/-- Placement of every Finish leaf of the known World client on the environment state. -/
theorem beaconHash_placed (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain)
    (s : JointA n mlSource KemSK P) (placed : Placed s.1) :
    ∀ r ∈ support ((jointRunA (zoom (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge
          exposed) setup wire index packet query))).run s), Placed r.2.1 :=
  query_placed _ _ (finish_step (P := P) setup selected pairs publicKey challenge exposed wire index packet query) s placed

end Environment

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal

/-! ## Dependency guards -/

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.auth_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.world_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.authEnv_world, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.begin_input, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.effects_program_input, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.lazy_lift, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.authenticate_run]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.accept_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.auth_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.accept_local]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finish_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.prefix_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.post_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finish_local, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.lens_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.prepare_front, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.post_front, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.runFrontend_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.readySlot_known]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.acceptCallback_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.accept_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.entry_congr]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finishCallback_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finish_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.simulate_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.entry_congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.authEnv_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.authEnv_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.lens_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.lens_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.begin_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.begin_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.world_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.world_placed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.world_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.world_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.auth_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.auth_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.readySlot_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.readySlot_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.prefix_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.prefix_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.post_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.post_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.accept_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.accept_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finish_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finish_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.entry_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.entry_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.acceptCallback_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.acceptCallback_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finishCallback_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.finishCallback_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.auth_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.auth_commute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.auth_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.auth_placed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.beaconHash_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.beaconHash_commute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.beaconHash_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.beaconHash_placed
