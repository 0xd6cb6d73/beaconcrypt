-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal
import BeaconcryptCore.Computational.RegistrationNativeBeaconEnvFinish
/-! Beacon frontend runs of the Finish callback for the archival route A' World client (A-FA-16c, frontend part).

The Finish callback of the later-disclosure entry family (the Codex side) runs its source prefix (owner lookup, InitSent moved to Aborted, the mandatory response authentication with the response digest R, the pinned Server ML-DSA verification and the transcript digest T, and the literal abort of every rejected response) and its post (first-record opening from the 108-byte entry, settlement, abort or Beacon installation) as World-only Beacon frontend programs on the tail of the entry state: owners from the tail, the environment journal erased from the Local World and passed through the program, and every World call answered on the record World coordinate followed by the native uniform-accounting mask (`EntryCallbacksFinish.runFrontend`). The World-external mirror (`LaterDisclosureWorldInterpreterLeaves.runFrontend`) emits the same restricted program as EnvEffects queries to the shared World and keeps the record World coordinate.

The Beacon frontend programs append to the record-request journal, so the World-free tail framework of A-FA-16b (`TailStep`, whose freedom clause forbids touching that journal) does not apply. `FrontStep` replaces freedom by the weaker preservation of the record World coordinate (`KeepsWorld`), which is all that placement needs, and keeps tail commutation and Codex input congruence; frontend steps compose by bind, map and a tail read that depends only on unmasked coordinates. `runFrontend_step` proves the frontend step for every World-only program that never reads the record-request journal (`RegistrationNativeBeaconEnvView.Stable`): the World effects agree with the masked World effects under the analysis view (`masked_view`), the masked outcome depends on the World only through that view, and journal stability transports through the World-only restriction (`restrict_map`). Journal stability is proved for the three concrete programs from the existing Beacon callback stability lemmas (`prepare_stable`, `rejected_stable`, `entryAfter_stable`), and `prepare_front` and `post_front` give the frontend steps of the Finish prefix and the known-mode Finish post. No probability bound, cryptographic assumption or execution premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (Quiet restrict OnlyWorld)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens)
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env liftLocal coins withWorld worldOf placeholder)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-! ## World-only restriction and routing -/

/-- Equal World-only Beacon frontend programs have equal World-only restrictions (the restriction proof is irrelevant). -/
theorem restrict_congr {V : Type} {a b : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) V} (same : a = b)
    (pa : a.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) (pb : b.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) :
    restrict a pa = restrict b pb := by
  subst same
  rfl

/-- The World-only restriction `ArchivalWordWorldOnly.restrict` commutes with mapping the result. -/
theorem restrict_map {V W : Type} (f : V → W) (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) V)
    (allowed : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)))
    (allowed' : (f <$> work).AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) :
    restrict (f <$> work) allowed' = f <$> restrict work allowed := by
  induction work using OracleComp.inductionOn with
  | pure value =>
    rw [restrict_congr (map_pure f value) allowed' trivial]
    rfl
  | query_bind request next ih =>
    rcases request with q | q
    · have same := map_bind f (liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl q))) next
      rw [restrict_congr same allowed' (same ▸ allowed')]
      change (liftM ((EnvEffects n).query q) >>= fun reply => restrict (f <$> next reply) _) =
        f <$> (liftM ((EnvEffects n).query q) >>= fun reply => restrict (next reply) _)
      refine Eq.trans ?_ (map_bind f _ _).symm
      exact bind_congr fun reply => ih reply _ _
    · exact False.elim (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1)

/-- Without a hidden slot the installation routing `LaterDisclosureWorldInterpreter.route` is the identity emission of EnvEffects queries. -/
theorem route_none :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route (n := n) none = QueryImpl.id' (EnvEffects n) := by
  funext q
  rcases q with coin | request
  · rfl
  · cases request with
    | installServer keyId binding kernel => cases kernel <;> rfl
    | installBeacon owner shell kernel => cases kernel <;> rfl
    | _ => rfl

section Stable
variable {ι : Type} {base : OracleSpec ι}
open RegistrationNativeBeaconEnvView (Stable)

/-- The entry-fed Beacon first-record opening, settlement and installation continuation `EntryCallbacksFinish.entryAfter` never reads the record-request journal (`RegistrationNativeBeaconEnvView.Stable`). -/
theorem entryAfter_stable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)) (output : Option PqxdhServerAuthKeySchedule.Output) :
    Stable (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter (n := n) (KemSK := KemSK) setup wire index owner ready output) := by
  have charge : ∀ kind, Stable (RegistrationBeaconChargedNative.charge (n := n) (KemSK := KemSK) (source := mlSource)
      (Auxiliary := RegistrationServerRoleBackend.State) kind) :=
    fun kind => RegistrationNativeBeaconEnvView.update_stable _ (fun _ => rfl)
  have read : ∀ query, Stable (RegistrationBeaconChargedNative.read (n := n) (source := mlSource)
      (Auxiliary := RegistrationServerRoleBackend.State) setup wire query) := fun query =>
    RegistrationNativeBeaconEnvView.bind_stable _ _ (charge _) (fun _ => RegistrationNativeBeaconEnvView.lift_stable _)
  have opened : ∀ agreed out, Stable (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
      (n := n) (mlSource := mlSource) setup wire agreed out) := by
    intro agreed out
    have body : Stable (simulateQ (RegistrationBeaconChargedSource.primitive
        (RegistrationBeaconChargedNative.read (n := n) (source := mlSource) (Auxiliary := RegistrationServerRoleBackend.State)
          setup wire)) (RegistrationBeaconSeed.program setup.source agreed out)) := by
      apply RegistrationNativeBeaconEnvView.program_stable
      intro query
      rw [RegistrationBeaconChargedSource.primitive, QueryImpl.apply_compose]
      exact RegistrationNativeBeaconEnvView.program_stable _ read _
    unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
    apply RegistrationNativeBeaconEnvView.bind_stable _ _ (charge _)
    intro first
    dsimp only
    split
    · exact RegistrationNativeBeaconEnvView.bind_stable _ _ (charge _) (fun _ => body)
    · exact body
  have settled : ∀ opened, Stable (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle
      (n := n) (KemSK := KemSK) index owner opened) := by
    intro opened
    cases opened with
    | fail error | div => exact RegistrationNativeBeaconEnvFinish.aborting_stable owner _
    | ok result =>
      cases result with
      | Err error => exact RegistrationNativeBeaconEnvFinish.aborting_stable owner _
      | Ok established =>
        dsimp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle]
        rw [RegistrationNativePlatformBeaconFinish.install_exact]
        apply RegistrationNativeBeaconEnvView.bind_stable _ _ (RegistrationNativeBeaconEnvCallbacks.effect_stable _)
        intro installed
        cases installed with
        | false => exact RegistrationNativeBeaconEnvFinish.aborting_stable owner _
        | true =>
          exact RegistrationNativeBeaconEnvView.bind_stable _ _ (RegistrationNativeBeaconEnvCallbacks.phase_stable index _)
            (fun _ => RegistrationNativeBeaconEnvView.pure_stable _)
  cases ready with
  | fail error | div => exact RegistrationNativeBeaconEnvFinish.aborting_stable owner _
  | ok value =>
    cases value with
    | none => cases output <;> exact RegistrationNativeBeaconEnvFinish.aborting_stable owner _
    | some ready =>
      cases output with
      | none => exact RegistrationNativeBeaconEnvFinish.aborting_stable owner _
      | some output => exact RegistrationNativeBeaconEnvView.bind_stable _ _ (opened _ output) settled

/-- The moved-InitSent and mandatory response-authentication prefix `ArchivalWordBeaconPrefix.prepare` (response digest R, pinned Server ML-DSA verification, transcript digest T) never reads the record-request journal. -/
theorem prepare_stable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    Stable (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare (n := n) (Auxiliary := RegistrationServerRoleBackend.State)
      setup index pending aborted packet (source := mlSource)) :=
  RegistrationNativeBeaconEnvView.bind_stable _ _ (RegistrationNativeBeaconEnvCallbacks.phase_stable index _)
    (fun _ => RegistrationNativeBeaconEnvView.program_stable _
      (RegistrationNativeBeaconEnvCallbacks.authentication_stable setup) _)

/-- The literal abort of a rejected Beacon response never reads the record-request journal. -/
theorem rejected_stable {Value : Type} (owner : Owner mlSource) (reply : Value) :
    Stable (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) owner reply) :=
  RegistrationNativeBeaconEnvFinish.aborting_stable owner reply

/-- The pre-verification rejection write-back (c5ed42a8) reads no omitted record-kind ledger. -/
theorem restored_stable {Value : Type} (index : Nat) (owner : Owner mlSource) (reply : Value) :
    Stable (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored (n := n) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) index owner reply) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored
  simp only [seqRight_eq_bind]
  exact RegistrationNativeBeaconEnvView.bind_stable _ _ (RegistrationNativeBeaconEnvCallbacks.phase_stable index _)
    (fun _ => RegistrationNativeBeaconEnvView.pure_stable reply)

end Stable

/-! ## World: masked effects -/

/-- The record-World effect followed by the native uniform-accounting mask (the World leaf `EntryCallbacksFinish.worldTail` of the entry Finish, on the record World alone). -/
noncomputable def maskedEff : QueryImpl (EnvEffects n) (StateT (World n) ProbComp) := fun query => StateT.mk fun w =>
  Prod.map id RegistrationNativeKemWorldUniform.mask <$> (PqxdhRecordLiftWorld.effects query).run w

/-- The entry Finish World interpreter on a tail is the masked World effect interpreter on its record World, for every EnvEffects program. -/
theorem worldTail_program {α : Type} (work : OracleComp (EnvEffects n) α) (t : Tail n mlSource KemSK P) (w : World n) :
    (simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.worldTail work).run (setWorld t w) =
      Prod.map id (setWorld t) <$> (simulateQ maskedEff work).run w := by
  refine (OracleComp.map_run_simulateQ_eq_of_query_map_eq maskedEff _ (setWorld t) (fun query w' => ?_) work w).symm
  change Prod.map id (setWorld t) <$> (Prod.map id RegistrationNativeKemWorldUniform.mask <$>
      (PqxdhRecordLiftWorld.effects query).run w') = _
  rw [Functor.map_map]
  rfl

/-- Masked and plain World effects have the same outcome under the analysis view `maskW`, for every EnvEffects program. -/
theorem masked_view {α : Type} (work : OracleComp (EnvEffects n) α) (w : World n) :
    Prod.map id maskW <$> (simulateQ PqxdhRecordLiftWorld.effects work).run w =
      Prod.map id maskW <$> (simulateQ maskedEff work).run w := by
  let viewed : QueryImpl (EnvEffects n) (StateT (World n) ProbComp) := fun query => StateT.mk fun x =>
    Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects query).run x
  have left := OracleComp.map_run_simulateQ_eq_of_query_map_eq maskedEff viewed maskW (fun query x => by
    change Prod.map id maskW <$> (Prod.map id RegistrationNativeKemWorldUniform.mask <$>
      (PqxdhRecordLiftWorld.effects query).run x) = Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects query).run (maskW x)
    rw [Functor.map_map, ← effects_input]
    congr 1) work w
  have right := OracleComp.map_run_simulateQ_eq_of_query_map_eq PqxdhRecordLiftWorld.effects viewed maskW (fun query x => by
    change Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects query).run x =
      Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects query).run (maskW x)
    exact effects_input _ x) work w
  rw [left, right]


/-! ## Front steps -/

/-- A joint tail computation keeps the record World coordinate of the tail on every reached outcome. -/
def KeepsWorld {α : Type} (j : StateT (Tail n mlSource KemSK P) (Env n) α) : Prop :=
  ∀ s : Tail n mlSource KemSK P × World n, ∀ r ∈ support ((jointRunT j).run s), r.2.1.world.world.1 = s.1.world.world.1

/-- The tail obligations of a Beacon frontend computation: tail commutation, Codex input congruence and preservation of the record World coordinate. Unlike `TailStep` it allows reading and writing the record-request journal, which the Beacon frontend programs append to. -/
structure FrontStep {α : Type} (j : StateT (Tail n mlSource KemSK P) (Env n) α) (c : StateT (Tail n mlSource KemSK P) ProbComp α) :
    Prop where
  commutes : TailCommutes j c
  input : TailInput c
  keeps : KeepsWorld j

/-- A tail step (which also leaves the record-request journal alone) is a frontend step. -/
theorem front_of_tail {α : Type} (j : StateT (Tail n mlSource KemSK P) (Env n) α) (c : StateT (Tail n mlSource KemSK P) ProbComp α)
    (step : TailStep j c) : FrontStep j c := by
  refine ⟨step.commutes, step.input, ?_⟩
  rintro ⟨t, w⟩ r reached
  have self := step.free t (t.world.world.1, t.world.recordRequests)
  change j.run t = _ at self
  rw [jointRunT_run] at reached
  change r ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects (j.run t)).run w) at reached
  rw [self, simulateQ_map, StateT.run_map, Functor.map_map, support_map] at reached
  obtain ⟨inner, _, rfl⟩ := reached
  rfl

/-- Pure tail computations are frontend steps. -/
theorem front_pure {α : Type} (value : α) :
    FrontStep (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) (pure value) (pure value) := by
  have step := tail_local_step (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) (pure value : StateT _ ProbComp α)
    (tailFree_pure value)
  rw [← pure_local] at step
  exact front_of_tail _ _ step

/-- The flattened joint tail run of a bind is the bind of the flattened runs. -/
theorem jointRunT_bind {α β : Type} (j : StateT (Tail n mlSource KemSK P) (Env n) α)
    (k : α → StateT (Tail n mlSource KemSK P) (Env n) β) (s : Tail n mlSource KemSK P × World n) :
    (jointRunT (j >>= k)).run s = (jointRunT j).run s >>= fun r => (jointRunT (k r.1)).run r.2 := by
  simp only [jointRunT_run, StateT.run_bind, simulateQ_bind, map_bind, bind_map_left]

/-- Frontend steps compose through monadic sequencing. -/
theorem front_bind {α β : Type} (j : StateT (Tail n mlSource KemSK P) (Env n) α) (c : StateT (Tail n mlSource KemSK P) ProbComp α)
    (k : α → StateT (Tail n mlSource KemSK P) (Env n) β) (d : α → StateT (Tail n mlSource KemSK P) ProbComp β)
    (first : FrontStep j c) (rest : ∀ value, FrontStep (k value) (d value)) : FrontStep (j >>= k) (c >>= d) := by
  have dIn : ∀ value u, Prod.map id maskT <$> (d value).run (maskT u) = Prod.map id maskT <$> (d value).run u :=
    fun value u => (rest value).input u
  refine ⟨fun s => ?_, fun t => ?_, fun s r reached => ?_⟩
  · rw [jointRunT_bind, map_bind]
    calc ((jointRunT j).run s >>= fun r =>
          Prod.map id (maskT ∘ fun s : Tail n mlSource KemSK P × World n => setWorld s.1 s.2) <$> (jointRunT (k r.1)).run r.2)
        = ((jointRunT j).run s >>= fun r => Prod.map id maskT <$> (d r.1).run (maskT (setWorld r.2.1 r.2.2))) := by
          refine bind_congr fun r => ?_
          rw [(rest r.1).commutes r.2, dIn]
      _ = (Prod.map id (maskT ∘ fun s : Tail n mlSource KemSK P × World n => setWorld s.1 s.2) <$> (jointRunT j).run s) >>=
            fun r => Prod.map id maskT <$> (d r.1).run r.2 := by
          rw [bind_map_left]
          rfl
      _ = (Prod.map id maskT <$> c.run (setWorld s.1 s.2)) >>= fun r => Prod.map id maskT <$> (d r.1).run r.2 := by
          rw [first.commutes s]
      _ = Prod.map id maskT <$> (c >>= d).run (setWorld s.1 s.2) := by
          rw [bind_map_left, StateT.run_bind, map_bind]
          refine bind_congr fun r => ?_
          exact dIn r.1 r.2
  · calc Prod.map id maskT <$> (c >>= d).run (maskT t)
        = (Prod.map id maskT <$> c.run (maskT t)) >>= fun r => Prod.map id maskT <$> (d r.1).run r.2 := by
          rw [bind_map_left, StateT.run_bind, map_bind]
          refine bind_congr fun r => ?_
          exact (dIn r.1 r.2).symm
      _ = (Prod.map id maskT <$> c.run t) >>= fun r => Prod.map id maskT <$> (d r.1).run r.2 := by
          rw [first.input t]
      _ = Prod.map id maskT <$> (c >>= d).run t := by
          rw [bind_map_left, StateT.run_bind, map_bind]
          refine bind_congr fun r => ?_
          exact dIn r.1 r.2
  · rw [jointRunT_bind, mem_support_bind_iff] at reached
    obtain ⟨middle, inMiddle, inLast⟩ := reached
    exact ((rest middle.1).keeps middle.2 r inLast).trans (first.keeps s middle inMiddle)

/-- Frontend steps are preserved by mapping the result. -/
theorem front_map {α β : Type} (f : α → β) (j : StateT (Tail n mlSource KemSK P) (Env n) α)
    (c : StateT (Tail n mlSource KemSK P) ProbComp α) (step : FrontStep j c) : FrontStep (f <$> j) (f <$> c) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact front_bind _ _ _ _ step (fun value => front_pure (f value))

/-- A frontend computation that reads the tail and continues with frontend steps, when the Codex continuation does not depend on the record World or the masked coordinates of the tail. -/
theorem front_get {α : Type} (k : Tail n mlSource KemSK P → StateT (Tail n mlSource KemSK P) (Env n) α)
    (d : Tail n mlSource KemSK P → StateT (Tail n mlSource KemSK P) ProbComp α)
    (set : ∀ t w, d (setWorld t w) = d t) (masked : ∀ t, d (maskT t) = d t) (steps : ∀ t, FrontStep (k t) (d t)) :
    FrontStep (get >>= k) (get >>= d) := by
  refine ⟨fun s => ?_, fun t => ?_, fun s r reached => ?_⟩
  · have joint : (jointRunT (get >>= k)).run s = (jointRunT (k s.1)).run s := by
      simp only [jointRunT_run, StateT.run_bind, StateT.run_get, pure_bind]
    have codex : (get >>= d).run (setWorld s.1 s.2) = (d s.1).run (setWorld s.1 s.2) := by
      simp only [StateT.run_bind, StateT.run_get, pure_bind, set]
    rw [joint, codex]
    exact (steps s.1).commutes s
  · have codex : ∀ u, (get >>= d).run u = (d u).run u := by
      intro u
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rw [codex, codex, masked]
    exact (steps t).input t
  · have joint : (jointRunT (get >>= k)).run s = (jointRunT (k s.1)).run s := by
      simp only [jointRunT_run, StateT.run_bind, StateT.run_get, pure_bind]
    rw [joint] at reached
    exact (steps s.1).keeps s r reached


/-! ## World views -/

/-- The World effects seen through the analysis view `maskW`. -/
noncomputable def viewedEff : QueryImpl (EnvEffects n) (StateT (World n) ProbComp) := fun query => StateT.mk fun x =>
  Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects query).run x

/-- The World effects of every EnvEffects program, seen through `maskW`, are the viewed effects from the masked World. -/
theorem effects_view {α : Type} (work : OracleComp (EnvEffects n) α) (w : World n) :
    Prod.map id maskW <$> (simulateQ PqxdhRecordLiftWorld.effects work).run w = (simulateQ viewedEff work).run (maskW w) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq PqxdhRecordLiftWorld.effects viewedEff maskW (fun query x => by
    change Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects query).run x =
      Prod.map id maskW <$> (PqxdhRecordLiftWorld.effects query).run (maskW x)
    exact effects_input _ x) work w

/-- The masked World effects of every EnvEffects program, seen through `maskW`, are the viewed effects from the masked World. -/
theorem maskedEff_view {α : Type} (work : OracleComp (EnvEffects n) α) (w : World n) :
    Prod.map id maskW <$> (simulateQ maskedEff work).run w = (simulateQ viewedEff work).run (maskW w) := by
  rw [← masked_view, effects_view]

/-- Every EnvEffects program run on the shared World is input-congruent for the analysis view. -/
theorem effects_program_input {α : Type} (work : OracleComp (EnvEffects n) α) (w : World n) :
    Prod.map id maskW <$> (simulateQ PqxdhRecordLiftWorld.effects work).run (maskW w) =
      Prod.map id maskW <$> (simulateQ PqxdhRecordLiftWorld.effects work).run w := by
  rw [effects_view, effects_view, maskW_idem]

/-- Every EnvEffects program under the masked World effects is input-congruent for the analysis view. -/
theorem maskedEff_input {α : Type} (work : OracleComp (EnvEffects n) α) (w : World n) :
    Prod.map id maskW <$> (simulateQ maskedEff work).run (maskW w) = Prod.map id maskW <$> (simulateQ maskedEff work).run w := by
  rw [maskedEff_view, maskedEff_view, maskW_idem]

/-! ## Frontend runs -/

section Frontend
open RegistrationNativeBeaconEnvView (Stable)
variable {Value : Type}

/-- The environment journal passed through a Beacon frontend program. -/
private abbrev Journal := RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State

/-- The masked tail outcome of a Beacon frontend run from its result, journal and World. -/
private def outcome (t : Tail n mlSource KemSK P)
    (r : ((Value × RegistrationNativeBeaconFrontend.State mlSource) × Journal) × World n) : Value × Tail n mlSource KemSK P :=
  (r.1.1.1, maskT { t with beacons := r.1.1.2, world := RegistrationWorldAgreementCompiler.join r.1.2 r.2 })

/-- The masked tail outcome depends on the World only through `maskW`. -/
private theorem outcome_view (t : Tail n mlSource KemSK P)
    (work : ProbComp (((Value × RegistrationNativeBeaconFrontend.State mlSource) × Journal) × World n)) :
    outcome t <$> work = outcome t <$> (Prod.map id maskW <$> work) := by
  rw [Functor.map_map]
  congr 1
  funext r
  simp only [outcome, Prod.map, id_eq, maskT, maskLocal, RegistrationWorldAgreementCompiler.join, maskW_idem]

/-- The masked tail outcome forgets the record-request journal. -/
private theorem outcome_erase (t : Tail n mlSource KemSK P)
    (work : ProbComp (((Value × RegistrationNativeBeaconFrontend.State mlSource) × Journal) × World n)) :
    outcome t <$> work = outcome t <$> (Prod.map (Prod.map id RegistrationNativeBeaconEnvView.erase) id <$> work) := by
  rw [Functor.map_map]
  congr 1

variable (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend n KemSK mlSource Value)
  (quiet : Quiet work)

/-- The joint frontend run, seen through the analysis view, as a function of the World effects of the restricted program. -/
private theorem front_joint (t : Tail n mlSource KemSK P) (w : World n) :
    Prod.map id (maskT ∘ fun s : Tail n mlSource KemSK P × World n => setWorld s.1 s.2) <$>
        (jointRunT (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend (P := P) none work quiet)).run (t, w) =
      outcome t <$> (simulateQ PqxdhRecordLiftWorld.effects
        (restrict ((work.run t.beacons).run (RegistrationWorldAgreementCompiler.erase t.world)) (quiet _ _))).run w := by
  have unfolded : (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend (P := P) none work quiet).run t =
      (fun result : (Value × RegistrationNativeBeaconFrontend.State mlSource) × Journal => (result.1.1, { t with
        beacons := result.1.2
        world := RegistrationWorldAgreementCompiler.join result.2
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.localWorld t.world) })) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route none)
        (restrict ((work.run t.beacons).run (RegistrationWorldAgreementCompiler.erase t.world)) (quiet _ _)) := rfl
  rw [jointRunT_run, unfolded, route_none, simulateQ_id', simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map]
  rfl

/-- The Codex frontend run, seen through the analysis view, as a function of the masked World effects of the restricted program. -/
private theorem front_codex (t : Tail n mlSource KemSK P) (w : World n) :
    Prod.map id maskT <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.runFrontend (P := P) work quiet).run (setWorld t w) =
      outcome t <$> (simulateQ maskedEff
        (restrict ((work.run t.beacons).run (RegistrationWorldAgreementCompiler.erase t.world)) (quiet _ _))).run w := by
  have unfolded : (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.runFrontend (P := P) work quiet).run (setWorld t w) =
      (fun result : ((Value × RegistrationNativeBeaconFrontend.State mlSource) × Journal) × Tail n mlSource KemSK P =>
        (result.1.1.1, { result.2 with
          beacons := result.1.1.2
          world := RegistrationWorldAgreementCompiler.join result.1.2 result.2.world.world.1 })) <$>
      (simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.worldTail
        (restrict ((work.run t.beacons).run (RegistrationWorldAgreementCompiler.erase t.world)) (quiet _ _))).run (setWorld t w) := rfl
  rw [unfolded, worldTail_program, Functor.map_map, Functor.map_map]
  rfl

/-- A journal-stable frontend program has the same journal-erased outcome from the journal-erased input. -/
private theorem erase_restrict (stable : Stable work) (owners : RegistrationNativeBeaconFrontend.State mlSource) (env : Journal) (w : World n) :
    Prod.map (Prod.map id RegistrationNativeBeaconEnvView.erase) id <$>
        (simulateQ maskedEff (restrict ((work.run owners).run (RegistrationNativeBeaconEnvView.erase env)) (quiet _ _))).run w =
      Prod.map (Prod.map id RegistrationNativeBeaconEnvView.erase) id <$>
        (simulateQ maskedEff (restrict ((work.run owners).run env) (quiet _ _))).run w := by
  have lifted : ∀ e, Prod.map (Prod.map id RegistrationNativeBeaconEnvView.erase) id <$>
      (simulateQ maskedEff (restrict ((work.run owners).run e) (quiet owners e))).run w =
      (simulateQ maskedEff (restrict (Prod.map id RegistrationNativeBeaconEnvView.erase <$> (work.run owners).run e)
        ((isQueryBound_map_iff _ (Prod.map id RegistrationNativeBeaconEnvView.erase) () _ _).2 (quiet owners e)))).run w := by
    intro e
    rw [restrict_map _ _ (quiet owners e), simulateQ_map, StateT.run_map]
    rfl
  rw [lifted, lifted]
  exact congrArg (fun program => (simulateQ maskedEff program).run w)
    (restrict_congr (RegistrationNativeBeaconEnvView.run_input work stable owners env).symm _ _)

/-- Every World-only Beacon frontend program that never reads the record-request journal gives a frontend step: the World-external run (EnvEffects emitted to the shared World, record World coordinate kept) and the entry run (World effects on the record World coordinate with the native uniform-accounting mask) agree under the analysis view. -/
theorem runFrontend_step (stable : Stable work) :
    FrontStep (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend (P := P) none work quiet)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.runFrontend (P := P) work quiet) := by
  refine ⟨fun s => ?_, fun t => ?_, fun s r reached => ?_⟩
  · rcases s with ⟨t, w⟩
    rw [front_joint, front_codex, outcome_view, masked_view, ← outcome_view]
  · have masked : maskT t = setWorld { t with world := { t.world with recordRequests := [] } } (maskW t.world.world.1) := rfl
    have self : (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.runFrontend (P := P) work quiet).run t =
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.runFrontend (P := P) work quiet).run
          (setWorld t t.world.world.1) := rfl
    rw [masked, front_codex, self, front_codex]
    change outcome t <$> (simulateQ maskedEff (restrict ((work.run t.beacons).run (RegistrationNativeBeaconEnvView.erase
      (RegistrationWorldAgreementCompiler.erase t.world))) (quiet _ _))).run (maskW t.world.world.1) = _
    rw [outcome_view, maskedEff_input, ← outcome_view, outcome_erase, erase_restrict work quiet stable, ← outcome_erase]
  · rcases s with ⟨t, w⟩
    have unfolded : (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend (P := P) none work quiet).run t =
        (fun result : (Value × RegistrationNativeBeaconFrontend.State mlSource) × Journal => (result.1.1, { t with
          beacons := result.1.2
          world := RegistrationWorldAgreementCompiler.join result.2
            (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.localWorld t.world) })) <$>
        simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route none)
          (restrict ((work.run t.beacons).run (RegistrationWorldAgreementCompiler.erase t.world)) (quiet _ _)) := rfl
    rw [jointRunT_run, unfolded, simulateQ_map, StateT.run_map, Functor.map_map, support_map] at reached
    obtain ⟨inner, _, rfl⟩ := reached
    rfl

end Frontend

/-! ## Prefix and post on the tail -/

section Programs
variable {ι : Type} {base : OracleSpec ι}

/-- The Finish prefix (owner lookup, InitSent moved to Aborted, mandatory response authentication with the response digest R and transcript digest T, literal abort of every rejected response) is a frontend step. -/
theorem prepare_front (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) (packet : Option registration.ResponsePacket) :
    FrontStep (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail (n := n) (mlSource := mlSource) (P := P)
        setup index packet)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.prepareTail setup index packet) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.prepareTail
  refine front_get _ _ (fun _ _ => rfl) (fun _ => rfl) (fun t => ?_)
  cases t.beacons[index]? with
  | none => exact front_pure _
  | some owner =>
    dsimp only
    cases owner.phase with
    | initSent pending oneTime =>
      dsimp only
      cases pending.aborted_state with
      | fail error => exact front_pure _
      | div => exact front_pure _
      | ok aborted =>
        dsimp only
        unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.activeTail
        refine front_bind _ _ _ _ (runFrontend_step _ _ (prepare_stable setup index pending aborted packet)) (fun reply => ?_)
        unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.choiceTail
        cases reply with
        | ok result =>
          cases result with
          | Err failure =>
            cases failure with
            | Rejected _ => exact front_map _ _ _ (runFrontend_step _ _ (restored_stable index owner _))
            | Aborted _ => exact front_map _ _ _ (runFrontend_step _ _ (rejected_stable owner _))
          | Ok authenticated => exact front_pure _
        | fail error => exact front_map _ _ _ (runFrontend_step _ _ (rejected_stable owner _))
        | div => exact front_map _ _ _ (runFrontend_step _ _ (rejected_stable owner _))
    | _ => exact front_pure _

/-- The Finish post (first-record opening from the entry, settlement, abort or Beacon installation) in known mode is a frontend step. -/
theorem post_front (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire) (index : Nat)
    (owner : Owner mlSource) (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output) :
    FrontStep (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail (n := n) (P := P) none
        setup wire index owner ready output)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.postTail setup wire index owner ready output) :=
  runFrontend_step _ _ (entryAfter_stable setup wire index owner ready output)

end Programs

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal

/-! ## Dependency guards -/

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.runFrontend_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.masked_view, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.restrict_map, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.worldTail_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.route_none, BeaconcryptCore.Computational.RegistrationNativeBeaconEnvView.run_input]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.prepare_front includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.runFrontend_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.prepare_stable, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.rejected_stable, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.restored_stable, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.front_get, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.front_bind, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.front_map]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.post_front includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.runFrontend_step, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.entryAfter_stable]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.restrict_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.restrict_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.restrict_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.restrict_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.route_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.route_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.entryAfter_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.entryAfter_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.prepare_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.prepare_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.rejected_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.rejected_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskedEff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskedEff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.worldTail_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.worldTail_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.masked_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.masked_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.KeepsWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.KeepsWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.FrontStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.FrontStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.front_of_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.front_of_tail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.front_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.front_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRunT_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointRunT_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.front_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.front_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.front_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.front_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.front_get' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.front_get

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.viewedEff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.viewedEff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.effects_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.effects_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskedEff_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskedEff_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.effects_program_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.effects_program_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskedEff_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskedEff_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.runFrontend_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.runFrontend_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.prepare_front' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.prepare_front

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.post_front' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.post_front
