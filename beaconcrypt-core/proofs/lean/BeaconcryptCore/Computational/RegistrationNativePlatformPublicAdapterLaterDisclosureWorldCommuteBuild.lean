-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuildService
/-! Per-request commutation of the Server Build for the archival route A' World client (A-FA-16d).

The later-disclosure entry family (`LaterDisclosureEntryCallbacks.family`, the Codex side) answers the low Build query by the entry Build `EntryCallbacksBuild.build`: the one-use root-reference frontend on the complete Local World, with the stored pin, `.peerPresent` occupancy, the AD transcript hash through the shared World `.hash` cache before the reservation, and the entry-fed first record, publication and installation. The World-external mirror (`LaterDisclosureWorldInterpreter.family`, the joint side) answers it by `WorldInterpreterBuild.build`: the same frontend over signing receipts and platform, with every World access an EnvEffects request. This module proves, for the known World client (empty slot choice `slotOf false`), that the two agree in the sense of `WorldCommuteLocal.Step`: from every joint state (entry state and shared World), the masked Codex image of the joint outcome is the masked Codex outcome from the Codex image of the joint state (`commutes`); the masked Codex outcome depends only on the masked Codex input (`input`); and the joint Build never writes the placeholder record World of its entry state (`placed`). The mask is `WorldCommuteLocal.maskJ`: it forgets only the World's private uniform/native/coin accounting and the write-only record-request journal.

The proof transports the leaf relations of `WorldCommuteBuildLeaves` and `WorldCommuteBuildService` through the generic frontend theorem `WorldCommuteBuildFrame.build_rel` (`frontend_sim`), so every frontend branch (no token, cancelled application, pin, completion lookup, preflight, occupancy, every AD-hash reply, refused reservation, record, signing, encoding and installation failure, control commit) is covered, and then rebuilds the entry state on both sides (`build_step`). `build_query_step` lifts this to the low Build query of the two families (raw application conversion and reply projection), and `build_commute`/`build_placed` give the environment-state forms through `WorldCommuteLocal.query_commute`/`query_placed`, with no premise beyond `Placed`. Only the known client is treated; the hidden client's Build differs at the completion choice (`WorldInterpreterBuild.choiceOf`), which is A-FA-19's kernel site. No cryptographic assumption, probability bound, execution equality or hop hypothesis is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationServerRootCompiler (Local)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World maskW maskLocal maskW_mask maskJ maskE joint
  codexRun jointRun codexRun_run jointRun_run lazy_lift Step EntryPlaced JointA jointA jointRunA query_commute query_placed)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env M Placed)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-! ## Generic: mapping a step -/

/-- The joint run of a mapped computation maps the reply. -/
private theorem jointRun_map {α β : Type} (f : α → β) (j : StateT (State n mlSource KemSK P) (Env n) α)
    (s : State n mlSource KemSK P × World n) :
    (jointRun (f <$> j)).run s = Prod.map f id <$> (jointRun j).run s := by
  rw [jointRun_run, jointRun_run, StateT.run_map, simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map]
  rfl

/-- The Codex run of a mapped computation maps the reply. -/
private theorem codexRun_map {α β : Type} (f : α → β)
    (c : StateT (State n mlSource KemSK P) (OracleComp RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.EntrySpec) α)
    (x : State n mlSource KemSK P × RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.EntryCache) :
    (codexRun (f <$> c)).run x = Prod.map f id <$> (codexRun c).run x := by
  rw [codexRun_run, codexRun_run, StateT.run_map, simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map]
  rfl

/-- A step stays a step after mapping both replies by the same function. -/
theorem step_map {α β : Type} (f : α → β) (j : StateT (State n mlSource KemSK P) (Env n) α)
    (c : StateT (State n mlSource KemSK P) (OracleComp RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.EntrySpec) α)
    (step : Step j c) : Step (f <$> j) (f <$> c) where
  commutes s := by
    have mapped := congrArg (fun distribution => Prod.map f id <$> distribution) (step.commutes s)
    simp only [Functor.map_map] at mapped
    rw [jointRun_map, codexRun_map, Functor.map_map, Functor.map_map]
    exact mapped
  input x := by
    have mapped := congrArg (fun distribution => Prod.map f id <$> distribution) (step.input x)
    simp only [Functor.map_map] at mapped
    rw [codexRun_map, codexRun_map, Functor.map_map, Functor.map_map]
    exact mapped
  placed s before r reached := by
    rw [jointRun_map, support_map] at reached
    obtain ⟨a, inside, rfl⟩ := reached
    exact step.placed s before a inside

section Build
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable {E ι Reader Response : Type} {base : OracleSpec ι}

/-- The complete one-use Build frontend: the entry frontend on the Local World against the World-external frontend at the empty slot choice, from every frontend state. -/
theorem frontend_sim (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp)) (erased : commitment.CommitmentTranscript)
    (reservePeer : StateT P ProbComp Bool) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512) (e : State n mlSource KemSK P) (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    Sim _ ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.frontend setup codec view failure allocation erased
        reservePeer sign helper writer hmac e.entries handle application).run front)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) setup.source view failure allocation erased
        reservePeer sign helper writer hmac e handle application).run front) :=
  build_rel sim_relational _ _ adHash_sim _ _ pin_sim _ _ (reserve_sim reservePeer) _ _
    (fun keyId => capability_sim (.peerPresent keyId)) _ _
    (service_sim setup codec view failure allocation erased sign helper writer hmac e) handle application front

end Build

/-- The analysis view absorbs the Current World uniform projection of the entry Build. -/
theorem maskLocal_maskWorld (l : Local n) :
    maskLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.maskWorld l) = maskLocal l := by
  simp only [maskLocal, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.maskWorld, maskW_mask]

/-- The entry state rebuilt by both Build callbacks from a viewed frontend outcome. -/
def rebuild (handle : Nat) (e : State n mlSource KemSK P)
    (cache : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.EntryCache)
    (v : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Reply (alloc.vec.Vec U8) ×
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × Local n × P) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Reply (alloc.vec.Vec U8) ×
      (State n mlSource KemSK P × RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.EntryCache) :=
  (v.1.1, ({ e with
    front := v.1.2
    world := v.2.1
    platform := v.2.2
    inFlight := (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle e).2.inFlight }, cache))

section Callback
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable {E ι : Type} {base : OracleSpec ι}

/-- The masked Codex Build outcome is the rebuilt state of the viewed native frontend outcome. -/
private theorem codex_run (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp)) (erased : commitment.CommitmentTranscript)
    (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (x : State n mlSource KemSK P × RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.EntryCache) :
    Prod.map id maskJ <$> (codexRun (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildCallback setup wire writer
      credential view failure allocation reservePeer erased helper handle application)).run x =
      rebuild handle x.1 x.2 <$> (nativeView <$> (((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.frontend
        setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure
        allocation erased reservePeer (RegistrationNativeMldsa.owned mlSource credential) helper writer setup.hmac x.1.entries handle
        application).run x.1.front).run x.1.world).run x.1.platform) := by
  rw [codexRun_run]
  change Prod.map id maskJ <$> (_ <$>
    (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl (OracleComp.liftComp (_ <$> _) _)).run x.2) = _
  rw [lazy_lift, Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
  rfl

/-- The masked Codex image of the joint Build outcome is the rebuilt state of the viewed World-external frontend outcome. -/
private theorem joint_run (setup : Setup base KemSK)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp)) (erased : commitment.CommitmentTranscript)
    (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (s : State n mlSource KemSK P × World n) :
    Prod.map id (maskJ ∘ joint) <$> (jointRun (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) setup credential view failure allocation
      erased reservePeer helper writer setup.hmac handle application)).run s =
      rebuild handle (joint s).1 (joint s).2 <$> (publicView (joint s).1.world <$>
        (simulateQ PqxdhRecordLiftWorld.effects
          (((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) setup.source view failure allocation
            erased reservePeer (RegistrationNativeMldsa.owned mlSource credential) helper writer setup.hmac (joint s).1 handle
            application).run (joint s).1.front).run ((joint s).1.world.world.2, (joint s).1.platform))).run
          (joint s).1.world.world.1) := by
  rw [jointRun_run]
  change Prod.map id (maskJ ∘ joint) <$> (_ <$> (simulateQ PqxdhRecordLiftWorld.effects (_ <$> _)).run s.2) = _
  rw [simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map, Functor.map_map]
  rfl

/-- The World-external Build never writes the record World coordinate of its entry state, for every slot choice (known and hidden clients). -/
theorem build_keeps (hide : State n mlSource KemSK P → RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
    (setup : Setup base KemSK) (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp)) (erased : commitment.CommitmentTranscript)
    (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.KeepsPlaced
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build hide setup credential view failure allocation erased
        reservePeer helper writer setup.hmac handle application) := by
  intro s before r reached
  rw [jointRun_run] at reached
  change r ∈ support (_ <$> (simulateQ PqxdhRecordLiftWorld.effects (_ <$> _)).run s.2) at reached
  rw [simulateQ_map, StateT.run_map, Functor.map_map, support_map] at reached
  obtain ⟨a, _, rfl⟩ := reached
  exact before

/-- The Build callback commutes (route A' A'2c): the World-external Build of the known World client against the entry Build of the later-disclosure family, as a `WorldCommuteLocal.Step`. -/
theorem build_step (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp)) (erased : commitment.CommitmentTranscript)
    (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build (n := n)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) setup credential view failure allocation
        erased reservePeer helper writer setup.hmac handle application)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildCallback setup wire writer credential view failure
        allocation reservePeer erased helper handle application) where
  commutes s := by
    rw [joint_run, codex_run]
    rw [frontend_sim setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view
      failure allocation erased reservePeer (RegistrationNativeMldsa.owned mlSource credential) helper writer setup.hmac (joint s).1
      handle application (joint s).1.front (joint s).1.world (joint s).1.platform]
  input x := by
    rw [codex_run, codex_run]
    have masked := native_input (frontend_sim setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation
      erased reservePeer (RegistrationNativeMldsa.owned mlSource credential) helper writer setup.hmac x.1 handle application x.1.front)
      x.1.world x.1.platform
    exact congrArg (fun distribution => rebuild handle x.1 x.2 <$> distribution) masked
  placed := build_keeps _ setup credential view failure allocation erased reservePeer helper writer handle application

end Callback

section Family
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- The low Build query of the two families (raw application conversion, typed Build callback, reply projection) commutes for the known World client. -/
theorem build_query_step (exposed : Bool) (session : Nat) (payload : Option (Slice U8)) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family setup checks representation created selected pairs
        publicKey challenge writer credential view failure allocation reserveRegistration reservePeer erased helper
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf (n := n) false) exposed
        (.inl (.inr (.build session payload))))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.family setup checks representation created selected pairs
        publicKey challenge wire route reserveFrame writer credential view failure allocation reserveRegistration reservePeer erased helper
        exposed (.inl (.inr (.build session payload)))) :=
  step_map _ _ _ (build_step setup wire credential view failure allocation erased reservePeer helper writer session
    (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)))

/-- Environment-state commutation of the known-client Build request (`LaterDisclosureWorldInterpreter.buildA false`), from every environment state and shared World. -/
theorem build_commute (handle : Nat) (application : Option (Slice U8)) (s : JointA n mlSource KemSK P) :
    Prod.map id (maskJ ∘ jointA) <$>
        (jointRunA (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.buildA (n := n) setup writer credential view
          failure allocation reservePeer erased helper false handle application)).run s =
      Prod.map id maskJ <$> (codexRun (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildCallback setup wire writer
        credential view failure allocation reservePeer erased helper handle application)).run (jointA s) :=
  query_commute _ _ (build_step setup wire credential view failure allocation erased reservePeer helper writer handle application) s

/-- The known-client Build request keeps the placeholder record World of the environment state on every reached outcome. -/
theorem build_placed (handle : Nat) (application : Option (Slice U8)) (s : JointA n mlSource KemSK P) (placed : Placed s.1) :
    ∀ r ∈ support ((jointRunA (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.buildA (n := n) setup writer
      credential view failure allocation reservePeer erased helper false handle application)).run s), Placed r.2.1 :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.placed_zoom _
    (build_keeps _ setup credential view failure allocation erased reservePeer helper writer handle application) s placed

end Family

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild

/-! ## Dependency guards -/

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.frontend_sim, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.service_sim, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.known_sim, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.record_sim, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.publication_sim, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.install_sim, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.adHash_sim, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.pin_sim, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.reserve_sim, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.capability_sim, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.sim_precompose, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_rel, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_keeps, BeaconcryptCore.Computational.RegistrationNativePlatformSourceRecordLower.bound, BeaconcryptCore.Computational.RegistrationNativePlatformRecordCompiler.interpret, BeaconcryptCore.Computational.RegistrationNativePlatformWorldEffectClosure.local_world, BeaconcryptCore.Computational.RegistrationNativePlatformPublicationCompiler.source, BeaconcryptCore.Computational.RegistrationNativePlatformServerCompletion.installWith_interpret, BeaconcryptCore.Computational.RegistrationNativeServerPinRecompute.native_exact, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.coins_mask, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.effects_input, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.lazy_lift]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_commute includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.query_commute]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_placed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_keeps, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.placed_zoom]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_query_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.step_map]

/-! ## Axiom dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.step_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.step_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.frontend_sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.frontend_sim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.maskLocal_maskWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.maskLocal_maskWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.rebuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.rebuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_query_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_query_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_commute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.build_placed
