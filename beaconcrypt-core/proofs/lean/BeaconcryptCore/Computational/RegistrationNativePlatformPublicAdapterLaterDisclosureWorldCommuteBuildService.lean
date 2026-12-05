-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuildLeaves
/-! Commutation of the Server Build completion service (A-FA-16d, service part).

The completion service of the entry Build (`EntryCallbacksBuild.entryService`) reads the 108-byte entry stored at Accept and runs the actual first record (with the source's two-KDF accounting prefix, the dynamic SourceSeal sealing, the World CTX commitment hash and the raw writer), the response publication (ML-DSA signing receipts and the stateful encoder) and the peer installation, all on the complete Local World. Its World-external mirror (`WorldInterpreterBuild.service`, known mode) runs Codex's restricted program `RegistrationNativePlatformServerRestrictedService.branch` at `Choice.known` of the same entry, whose effects are collapsed into EnvEffects requests (`WorldInterpreterBuild.collapse`).

`SimR α x₁ x₂` is `Sim α x₁ (collapse x₂)` for a restricted program `x₂`; it is again closed under `pure` and `bind`, and closed under simulation of any program by related leaf handlers (`simR_simulate`). Every restricted program, collapsed and run against the shared record World, agrees under the analysis view with Codex's World effect closure `RegistrationNativePlatformWorldEffectClosure.implementation` (World effects plus public coins), from any World with the same view (`collapse_view`, `closure_input`). The three stages are then reduced to Codex's existing full-Local source theorems: the first record to `RegistrationNativePlatformSourceRecordLower.bound`, `RegistrationNativePlatformRecordCompiler.interpret` and `RegistrationNativePlatformWorldEffectClosure.local_world` (`record_sim`); the publication to `RegistrationNativePlatformPublicationCompiler.source` (`publication_sim`); the installation to the native effect lens (`install_sim`). These theorems keep the agreement state and request log of the Local World, so the relation holds on the complete Local World, not only on Codex's stripped receipt/platform/World view. `known_sim` composes them in the source order (record, then publication only after a successful record, then installation only after a successful publication) and `service_sim` gives the completion service for every control, reference and public initializer; the default branch (no entry) is the same pure refusal on both sides. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild
open PqxdhRecordLiftInterface (EnvEffects)
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationServerRootCompiler (Local)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World maskW maskLocal maskW_idem coins_mask
  effects_input)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env M collapse)
variable {n : Nat} {P : Type}

/-! ## Restricted programs -/

/-- Codex's restricted Build monad: signing receipts and platform over EnvEffects plus public coins. -/
abbrev Restricted (n : Nat) (P : Type) :=
  StateT (RegistrationNativePlatformBoundCompiler.PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n))

/-- A native computation and a restricted program, related after collapsing the program's effects into EnvEffects requests. -/
def SimR (α : Type) (x₁ : Native n P α) (x₂ : Restricted n P α) : Prop := Sim α x₁ (collapse x₂)

/-- Collapsing a pure restricted program gives the pure value. -/
theorem collapse_pure {α : Type} (value : α) : collapse (pure value : Restricted n P α) = pure value := by
  funext before
  simp only [collapse, StateT.run_pure, simulateQ_pure]
  rfl

/-- Collapsing commutes with `bind`. -/
theorem collapse_bind {α β : Type} (x : Restricted n P α) (k : α → Restricted n P β) :
    collapse (x >>= k) = collapse x >>= fun value => collapse (k value) := by
  apply StateT.ext
  intro before
  show simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect ((x >>= k).run before) =
    (collapse x >>= fun value => collapse (k value)).run before
  rw [StateT.run_bind, StateT.run_bind, simulateQ_bind]
  rfl

/-- The collapsed relation is closed under `pure` and `bind`. -/
theorem simR_relational : Relational (SimR (n := n) (P := P)) where
  pure value := by
    unfold SimR
    rw [collapse_pure]
    exact sim_pure value
  bind x₁ x₂ k₁ k₂ first rest := by
    unfold SimR
    rw [collapse_bind]
    exact sim_bind _ _ _ _ first rest

/-- Simulation of any program by related leaf handlers gives related computations. -/
theorem simR_simulate {κ α : Type} {spec : OracleSpec κ} (h₁ : QueryImpl spec (Native n P)) (h₂ : QueryImpl spec (Restricted n P))
    (leaf : ∀ query, SimR _ (h₁ query) (h₂ query)) (work : OracleComp spec α) :
    SimR α (simulateQ h₁ work) (simulateQ h₂ work) := by
  induction work using OracleComp.inductionOn with
  | pure value =>
    simp only [simulateQ_pure]
    exact simR_relational.pure value
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact simR_relational.bind _ _ _ _ (leaf query) ih

/-! ## The World effect closure under the analysis view -/

/-- Codex's World effect closure followed by the analysis view of the World. -/
private noncomputable def viewImpl :
    QueryImpl (RegistrationNativePlatformEffectCompiler.Spec n) (StateT (World n) ProbComp) := fun query => fun s =>
  Prod.map id maskW <$> (RegistrationNativePlatformWorldEffectClosure.implementation query).run s

/-- A World coin request, seen through the analysis view, is a plain coin that keeps the viewed World. -/
private theorem coin_effect (coin : unifSpec.Domain) (s : World n) :
    Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects (.inl coin)).run s =
      (fun value => (value, maskW s)) <$> (unifSpec.query coin : ProbComp _) := by
  have masked := coins_mask (n := n) (unifSpec.query coin : ProbComp _) s
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins, simulateQ_spec_query,
    RegistrationWorldCoinCompiler.envCoin] at masked
  exact masked

/-- A collapsed restricted program against the shared World, seen through the analysis view, is the viewed closure from the viewed World. -/
private theorem collapse_program {β : Type} (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) β) (w : World n) :
    Prod.map id maskW <$> (simulateQ PqxdhRecordLiftWorld.effects
      (simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect work)).run w =
      (simulateQ viewImpl work).run (maskW w) := by
  rw [← QueryImpl.simulateQ_compose]
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq
  intro query s
  cases query with
  | inl effect =>
    simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect,
      simulateQ_spec_query]
    exact effects_input effect s
  | inr coin =>
    simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect,
      simulateQ_spec_query]
    rw [coin_effect]
    change _ = Prod.map id maskW <$> (StateT.lift (unifSpec.query coin : ProbComp _) : StateT (World n) ProbComp _).run (maskW s)
    rw [StateT.run_lift, bind_pure_comp, Functor.map_map]
    congr 1
    funext value
    show (value, maskW s) = (value, maskW (maskW s))
    rw [maskW_idem]

/-- Codex's World effect closure, seen through the analysis view, is the viewed closure from the viewed World. -/
private theorem closure_program {β : Type} (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) β) (w : World n) :
    Prod.map id maskW <$> (simulateQ RegistrationNativePlatformWorldEffectClosure.implementation work).run w =
      (simulateQ viewImpl work).run (maskW w) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq
  intro query s
  cases query with
  | inl effect => exact effects_input effect s
  | inr coin =>
    change Prod.map id maskW <$> (StateT.lift (unifSpec.query coin : ProbComp _) : StateT (World n) ProbComp _).run s =
      Prod.map id maskW <$> (StateT.lift (unifSpec.query coin : ProbComp _) : StateT (World n) ProbComp _).run (maskW s)
    rw [StateT.run_lift, StateT.run_lift, bind_pure_comp, bind_pure_comp, Functor.map_map, Functor.map_map]
    congr 1
    funext value
    show (value, maskW s) = (value, maskW (maskW s))
    rw [maskW_idem]

/-- A collapsed restricted program run against the shared World agrees under the analysis view with Codex's World effect closure. -/
theorem collapse_view {α : Type} (L : Local n)
    (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) (α × RegistrationNativePlatformBoundCompiler.PublicState P))
    (w : World n) :
    publicView L <$> (simulateQ PqxdhRecordLiftWorld.effects
      (simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect work)).run w =
      publicView L <$> (simulateQ RegistrationNativePlatformWorldEffectClosure.implementation work).run w := by
  have viewed : (publicView (α := α) (P := P) L) = publicView L ∘ Prod.map id maskW :=
    funext fun r => (publicView_maskW L r).symm
  have first := congrArg (fun distribution => publicView L <$> distribution) (collapse_program work w)
  have second := congrArg (fun distribution => publicView L <$> distribution) (closure_program work w)
  simp only [Functor.map_map] at first second
  rw [viewed]
  exact first.trans second.symm

/-- Codex's World effect closure, seen through the analysis view, depends only on the view of its starting World. -/
theorem closure_input {α : Type} (L : Local n)
    (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) (α × RegistrationNativePlatformBoundCompiler.PublicState P))
    (w w' : World n) (same : maskW w' = maskW w) :
    publicView L <$> (simulateQ RegistrationNativePlatformWorldEffectClosure.implementation work).run w' =
      publicView L <$> (simulateQ RegistrationNativePlatformWorldEffectClosure.implementation work).run w := by
  have viewed : (publicView (α := α) (P := P) L) = publicView L ∘ Prod.map id maskW :=
    funext fun r => (publicView_maskW L r).symm
  have first := congrArg (fun distribution => publicView L <$> distribution) (closure_program work w')
  have second := congrArg (fun distribution => publicView L <$> distribution) (closure_program work w)
  rw [same] at first
  simp only [Functor.map_map] at first second
  rw [viewed]
  exact first.trans second.symm

/-- A native computation that agrees with the World effect closure of a restricted program is related to the program. -/
theorem closure_sim {α : Type} (x₁ : Native n P α) (x₂ : Restricted n P α)
    (agree : ∀ (L : Local n) (p : P), nativeView <$> (x₁.run L).run p =
      publicView L <$> (simulateQ RegistrationNativePlatformWorldEffectClosure.implementation (x₂.run (L.world.2, p))).run L.world.1) :
    SimR α x₁ x₂ := by
  intro L p
  rw [agree L p]
  exact (collapse_view L (x₂.run (L.world.2, p)) L.world.1).symm

/-! ## Stage leaves -/

/-- The analysis view absorbs Codex's native/coin projection. -/
private theorem maskW_project (w : World n) : maskW (RegistrationNativeWorldView.project w) = maskW w := by
  unfold maskW
  rw [RegistrationNativeWorldView.project_idempotent]

/-- The analysis view of a Local World absorbs Codex's record-World source projection. -/
private theorem maskLocal_project (l : Local n) :
    maskLocal (RegistrationServerRecordWorldSource.project l) = maskLocal l := by
  unfold maskLocal RegistrationServerRecordWorldSource.project
  rw [maskW_project]

/-- The analysis view of Codex's restored publication state is the view of the Local World with the resulting World and receipts. -/
private theorem maskLocal_restored (L : Local n) (w : World n) (receipts : List RegistrationSigningShared.Receipt) :
    maskLocal (RegistrationNativePlatformSigningCompiler.restored L w receipts) = maskLocal { L with world := (w, receipts) } := by
  unfold maskLocal RegistrationNativePlatformSigningCompiler.restored RegistrationServerRecordWorldSource.project
  rw [maskW_project]

/-- A restricted EnvEffects request collapses to the request itself. -/
theorem collapse_effect (query : (EnvEffects n).Domain) :
    collapse (RegistrationNativePlatformEffectCompiler.effect (Platform := RegistrationNativePlatformBoundCompiler.PublicState P) query) =
      StateT.lift ((EnvEffects n).query query : Env n _) := by
  apply StateT.ext
  intro before
  show simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect
      ((StateT.lift ((RegistrationNativePlatformEffectCompiler.Spec n).query (.inl query) :
        OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) _) :
        Restricted n P _).run before) = (StateT.lift ((EnvEffects n).query query : Env n _) : M n P _).run before
  rw [StateT.run_lift, StateT.run_lift, simulateQ_bind, simulateQ_spec_query]
  simp only [simulateQ_pure]
  rfl

section Stages
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable {E ι KemSK Reader Response : Type} {base : OracleSpec ι}

/-- The first record: the actual source record with the dynamic SourceSeal sealing, the World CTX commitment hash and the raw writer, against Codex's restricted record compiler (`RegistrationNativePlatformRecordCompiler.record`), on the complete Local World. -/
theorem record_sim (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (output : PqxdhServerAuthKeySchedule.Output) :
    SimR (n := n) _
      (RegistrationNativePlatformBoundPublication.record
        (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
        (RegistrationNativePlatformSourceBuild.write helper) initial output)
      (RegistrationNativePlatformBoundCompiler.liftPlatform
        (RegistrationNativePlatformRecordCompiler.record setup.source view failure allocation erased helper initial output)) := by
  apply closure_sim
  intro L p
  have bound := RegistrationNativePlatformSourceRecordLower.bound (n := n) (m := StateT P ProbComp)
    RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation erased helper initial output L
  rw [← RegistrationNativePlatformRecordCompiler.interpret setup view failure allocation erased helper initial output] at bound
  calc nativeView <$> ((RegistrationNativePlatformBoundPublication.record
          (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
          (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
          (RegistrationNativePlatformSourceBuild.write helper) initial output).run L).run p
      = (fun r : (RustM RegistrationServerRecordExecutor.Result × Local n) × P => (r.1.1, maskLocal r.1.2, r.2)) <$>
          ((Prod.map id RegistrationServerRecordWorldSource.project <$> (RegistrationNativePlatformBoundPublication.record
            (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
            (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
            (RegistrationNativePlatformSourceBuild.write helper) initial output).run L).run p) := by
        rw [StateT.run_map, Functor.map_map]
        congr 1
        funext r
        show (r.1.1, maskLocal r.1.2, r.2) = (r.1.1, maskLocal (RegistrationServerRecordWorldSource.project r.1.2), r.2)
        rw [maskLocal_project]
    _ = (fun r : (RustM RegistrationServerRecordExecutor.Result × Local n) × P => (r.1.1, maskLocal r.1.2, r.2)) <$>
          ((RegistrationNativePlatformEffectCompiler.close
            (RegistrationNativePlatformRecordCompiler.record setup.source view failure allocation erased helper initial output)).run
            (RegistrationServerRecordWorldSource.project L)).run p := by rw [bound]
    _ = (fun r : (RustM RegistrationServerRecordExecutor.Result × Local n) × P => (r.1.1, maskLocal r.1.2, r.2)) <$>
          ((fun result => ((result.1.1, RegistrationNativePlatformWorldEffectClosure.attach (RegistrationServerRecordWorldSource.project L)
            result.1.2), result.2)) <$>
          ((RegistrationNativePlatformWorldEffectClosure.close
            (RegistrationNativePlatformRecordCompiler.record setup.source view failure allocation erased helper initial output)).run
            (RegistrationServerRecordWorldSource.project L).world.1).run p) := by
        rw [RegistrationNativePlatformWorldEffectClosure.local_world]
    _ = publicView L <$> (simulateQ RegistrationNativePlatformWorldEffectClosure.implementation
          ((RegistrationNativePlatformBoundCompiler.liftPlatform
            (RegistrationNativePlatformRecordCompiler.record setup.source view failure allocation erased helper initial output)).run
            (L.world.2, p))).run (RegistrationNativeWorldView.project L.world.1) := by
        change _ = publicView L <$> (simulateQ RegistrationNativePlatformWorldEffectClosure.implementation
          ((fun result => (result.1, (L.world.2, result.2))) <$>
            (RegistrationNativePlatformRecordCompiler.record setup.source view failure allocation erased helper initial output).run p)).run
            (RegistrationNativeWorldView.project L.world.1)
        rw [simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map]
        change (fun a => _) <$> ((fun result => ((result.1.1, result.2), result.1.2)) <$>
          (simulateQ RegistrationNativePlatformWorldEffectClosure.implementation
            ((RegistrationNativePlatformRecordCompiler.record setup.source view failure allocation erased helper initial output).run p)).run
            (RegistrationServerRecordWorldSource.project L).world.1) = _
        rw [Functor.map_map]
        rfl
    _ = publicView L <$> (simulateQ RegistrationNativePlatformWorldEffectClosure.implementation
          ((RegistrationNativePlatformBoundCompiler.liftPlatform
            (RegistrationNativePlatformRecordCompiler.record setup.source view failure allocation erased helper initial output)).run
            (L.world.2, p))).run L.world.1 := closure_input L _ _ _ (maskW_project _)

omit primitive in
/-- The response publication: actual ML-DSA signing with internal receipts and the stateful encoder, against Codex's restricted publication compiler (`RegistrationNativePlatformPublicationCompiler.target`), on the complete Local World. -/
theorem publication_sim (hkdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (frame : RawCtxMixedShared.Writer)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (response : registration.ServerResponseHash) :
    SimR (n := n) _
      (RegistrationNativePlatformServerPublication.program
        (RegistrationNativePlatformServerCompletion.outgoing RegistrationNativePlatformMldsaProgram.coins sign)
        (RegistrationNativePlatformSourceBuild.encode writer) response)
      (simulateQ (RegistrationNativePlatformPublicationCompiler.target hkdf frame sign writer)
        (RegistrationNativePlatformPublicationCompiler.program response)) := by
  apply closure_sim
  intro L p
  have source := RegistrationNativePlatformPublicationCompiler.source (n := n) hkdf frame sign writer L response p
  have flat : (simulateQ (RegistrationNativePlatformPublicationCompiler.closed hkdf frame sign writer)
      (RegistrationNativePlatformPublicationCompiler.program response)).run ((L.world.2, p), L.world.1) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ RegistrationNativePlatformWorldEffectClosure.implementation
          ((simulateQ (RegistrationNativePlatformPublicationCompiler.target hkdf frame sign writer)
            (RegistrationNativePlatformPublicationCompiler.program response)).run (L.world.2, p))).run L.world.1 := by
    unfold RegistrationNativePlatformPublicationCompiler.closed
    rw [OracleComp.simulateQ_flattenStateT_run, ← QueryImpl.simulateQ_mapStateTBase_run, bind_pure_comp]
  calc nativeView <$> ((RegistrationNativePlatformServerPublication.program
          (RegistrationNativePlatformServerCompletion.outgoing RegistrationNativePlatformMldsaProgram.coins sign)
          (RegistrationNativePlatformSourceBuild.encode writer) response).run L).run p
      = (fun r : RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8)) × Local n × P => (r.1, maskLocal r.2.1, r.2.2)) <$>
          ((fun r => (r.1.1, (RegistrationServerRecordWorldSource.project r.1.2, r.2))) <$>
            ((RegistrationNativePlatformServerPublication.program
              (RegistrationNativePlatformServerCompletion.outgoing RegistrationNativePlatformMldsaProgram.coins sign)
              (RegistrationNativePlatformSourceBuild.encode writer) response).run L).run p) := by
        rw [Functor.map_map]
        congr 1
        funext r
        show (r.1.1, maskLocal r.1.2, r.2) = (r.1.1, maskLocal (RegistrationServerRecordWorldSource.project r.1.2), r.2)
        rw [maskLocal_project]
    _ = (fun r : RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8)) × Local n × P => (r.1, maskLocal r.2.1, r.2.2)) <$>
          (Prod.map id (RegistrationNativePlatformPublicationCompiler.view L) <$>
            (simulateQ (RegistrationNativePlatformPublicationCompiler.closed hkdf frame sign writer)
              (RegistrationNativePlatformPublicationCompiler.program response)).run ((L.world.2, p), L.world.1)) := by
        rw [source]
    _ = publicView L <$> (simulateQ RegistrationNativePlatformWorldEffectClosure.implementation
          ((simulateQ (RegistrationNativePlatformPublicationCompiler.target hkdf frame sign writer)
            (RegistrationNativePlatformPublicationCompiler.program response)).run (L.world.2, p))).run L.world.1 := by
        rw [flat, Functor.map_map, Functor.map_map]
        congr 1
        funext r
        show (r.1.1, maskLocal (RegistrationNativePlatformSigningCompiler.restored L r.2 r.1.2.1), r.1.2.2) =
          (r.1.1, maskLocal { L with world := (r.2, r.1.2.1) }, r.1.2.2)
        rw [maskLocal_restored]

omit primitive in
/-- The native peer installation after a publication is the native effect lens of the World-external installation program. -/
theorem knownAfter_native (control : pqxdh.ServerState)
    (published : RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8))) :
    (RegistrationNativePlatformServerCompletion.continueResult published
      (RegistrationNativePlatformServerCompletion.installWith
        (RegistrationNativePlatformServerCompletion.capability (Auxiliary := RegistrationServerRoleBackend.State)
          RegistrationNativePlatformMldsaProgram.coins) control) : Native n P _) =
      simulateQ (RegistrationNativePlatformPairedServerService.nativeEffects RegistrationNativePlatformMldsaProgram.coins)
        (RegistrationNativePairedServerService.knownAfter control published) := by
  cases published with
  | fail error =>
    change _ = simulateQ _ (pure _)
    rw [simulateQ_pure]
    rfl
  | div =>
    change _ = simulateQ _ (pure _)
    rw [simulateQ_pure]
    rfl
  | ok result =>
    cases result with
    | Err previous =>
      change _ = simulateQ _ (pure _)
      rw [simulateQ_pure]
      rfl
    | Ok publishedResponse =>
      have body : RegistrationNativePairedServerService.knownInstall (n := n) control publishedResponse =
          RegistrationNativePlatformServerCompletion.installWith
            (fun query => ((EnvEffects n).query (.inr query) : OracleComp (EnvEffects n) _)) control publishedResponse := rfl
      change _ = simulateQ _ (RegistrationNativePairedServerService.knownInstall control publishedResponse)
      rw [body, RegistrationNativePlatformServerCompletion.installWith_interpret]
      apply congrArg (fun capability => RegistrationNativePlatformServerCompletion.installWith capability control publishedResponse)
      funext query
      rw [simulateQ_spec_query]
      rfl

/-- The installation program: every EnvEffects request of the native effect lens against Codex's restricted effect. -/
theorem install_sim (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (output : PqxdhServerAuthKeySchedule.Output)
    {α : Type} (work : OracleComp (EnvEffects n) α) :
    SimR (n := n) (P := P) α (simulateQ (RegistrationNativePlatformPairedServerService.nativeEffects RegistrationNativePlatformMldsaProgram.coins) work)
      (simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer initial output ∘ₛ
        RegistrationNativePlatformPairedServerCompiler.forward) work) := by
  apply simR_simulate
  intro query
  unfold SimR
  rw [QueryImpl.apply_compose]
  change Sim _ _ (collapse (simulateQ _ ((RegistrationNativePlatformPairedServerCompiler.WorkSpec n).query (.inr query) :
    OracleComp (RegistrationNativePlatformPairedServerCompiler.WorkSpec n) _)))
  rw [simulateQ_spec_query]
  change Sim _ _ (collapse (RegistrationNativePlatformEffectCompiler.effect query))
  rw [collapse_effect]
  exact effect_sim query

/-- The complete known-mode completion: the entry-fed first record with the source's KDF accounting prefix, the publication only after a successful record and the installation only after a successful publication, against Codex's restricted known branch at the same entry. -/
theorem known_sim (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp)) (erased : commitment.CommitmentTranscript)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial) (output : PqxdhServerAuthKeySchedule.Output) :
    Sim (n := n) (P := P) _
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.entryFinish RegistrationNativePlatformMldsaProgram.coins
        (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
        sign helper writer control initial output)
      (collapse (RegistrationNativePlatformServerRestrictedService.branch setup.source view failure allocation erased helper sign writer
        control initial (.known output))) := by
  show SimR _ _ (simulateQ (RegistrationNativePlatformPairedServerCompiler.target setup.source view failure allocation erased helper sign
    writer initial output) (RegistrationNativePlatformPairedServerCompiler.known control))
  unfold RegistrationNativePlatformPairedServerCompiler.known
  simp only [simulateQ_bind, simulateQ_spec_query, ← QueryImpl.simulateQ_compose]
  change SimR _ _ (simulateQ (RegistrationNativePlatformBoundCompiler.target setup.source view failure allocation erased helper sign writer
    initial output) RegistrationNativePlatformBoundCompiler.program >>= _)
  unfold RegistrationNativePlatformBoundCompiler.program
  simp only [simulateQ_bind, simulateQ_spec_query, bind_assoc]
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.entryFinish
  refine simR_relational.bind _ _ _ _
    (sim_precompose _ _ (record_sim setup codec view failure allocation erased helper initial output)) (fun completed => ?_)
  have installed := fun published => (knownAfter_native (n := n) (P := P) control published) ▸
    install_sim setup.source view failure allocation erased helper sign writer initial output
      (RegistrationNativePairedServerService.knownAfter control published)
  cases completed with
  | fail error =>
    simp only [RegistrationNativePlatformServerPublication.continueResult, simulateQ_pure, pure_bind]
    exact installed (.fail error)
  | div =>
    simp only [RegistrationNativePlatformServerPublication.continueResult, simulateQ_pure, pure_bind]
    exact installed .div
  | ok result =>
    cases result with
    | Err previous =>
      simp only [RegistrationNativePlatformServerPublication.continueResult, simulateQ_pure, pure_bind]
      exact installed (.ok (.Err previous))
    | Ok response =>
      simp only [RegistrationNativePlatformServerPublication.continueResult, simulateQ_spec_query]
      exact simR_relational.bind _ _ _ _ (publication_sim setup.source (fun _ => none) sign writer response) installed

variable {mlSource : RegistrationNativeMldsa.Source}

/-- The known-mode completion service: the entry-fed native service against the World-external service at the empty slot choice, for every control, reference and public initializer. -/
theorem service_sim (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp)) (erased : commitment.CommitmentTranscript)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (e : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key) (initial : RegistrationBoundKeySchedule.PublicInitial) :
    Sim (n := n) (P := P) _
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.entryService RegistrationNativePlatformMldsaProgram.coins
        setup (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
        sign helper writer hmac e.entries control reference initial)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) setup.source view failure allocation erased
        helper sign writer hmac e control reference initial) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.entryService
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
  cases RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup setup.source hmac e.entries reference with
  | none => exact sim_pure _
  | some output => exact known_sim setup codec view failure allocation erased sign helper writer control initial output

end Stages

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild

/-! ## Axiom dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.Restricted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.Restricted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.SimR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.SimR

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.collapse_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.collapse_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.collapse_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.collapse_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.simR_relational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.simR_relational

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.simR_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.simR_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.collapse_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.collapse_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.closure_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.closure_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.closure_sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.closure_sim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.collapse_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.collapse_effect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.record_sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.record_sim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.publication_sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.publication_sim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.knownAfter_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.knownAfter_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.install_sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.install_sim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.known_sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.known_sim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.service_sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.service_sim
