-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownGhost
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownFinishFlight
/-! World-side in-flight frames of the decorated known client (A-FA-17 step V1, first half).

The flight chain `WK.Receipt` … `WK.FinishFlight` is stated for the entry-callback leaves (`OracleComp EntrySpec`). The World leaves of `WorldInterpreterLeaves`/`WorldInterpreterBuild`/`WorldInterpreterQuiet` run in `Env n` but share the State-level operations (`remember`, `take`, `retained`, `leave tailLens`, `entryPut`), so the State-level facts (`FlightRefs`, `FlightOutcomeRooted`, `retained_flight_refs`, `take_flight_refs`, `cold_flight_refs`) are reused and only the monad-level traversals are mirrored here.

* Presence: the World `receive` either keeps the state or is `remember` of its key (`world_receive_shape`).
* Driver: one bounded driver run issues at most one presence query, so it prepends at most one key; the key carries the word of the last KEM reply, and a word property `Good` that every KEM reply satisfies holds for it (`world_drive`).
* Phase: the early KEM provider never clears its phase (`early_mono`) and produces an atom encapsulation word only when it sets the phase (`early_atom`); hence a Server agreement reply with an atom word flips the phase (`server_old_good`).
* Accept prepends at most one key, and an atom key only together with a phase flip (`world_accept_step`); Build prepends at most the reference of the taken live token (`world_build_step`); Finish prepends at most one key and its ready query carries a received reference (`ghost_finish_step`); quiet callbacks keep the in-flight list and the live store (`world_quiet_step`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open PqxdhSecretInputKdf (HmacSha512)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State remember)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env atomMessages)

/-! ## Generic simulation facts -/

/-- A simulation never leaves the support of the simulated computation (every query of the source has full support). -/
theorem count_support_simulate {ι ι' α : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) (oa : OracleComp spec α) :
    support (simulateQ impl oa) ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t oa ih =>
    intro y hy
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      mem_support_bind_iff] at hy
    obtain ⟨r, -, hr⟩ := hy
    simp only [mem_support_bind_iff]
    exact ⟨r, by simp, ih r hr⟩

/-- Invariant plus potential: if every query keeps the invariant and raises the potential by at most one on marked queries and not at all otherwise, a computation with at most `k` marked queries raises it by at most `k`. -/
theorem count_potential {ι ι' σ α : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (inv : σ → Prop) (potential : σ → Nat)
    (p : ι → Prop) [DecidablePred p]
    (step : ∀ t s, inv s → ∀ y ∈ support ((impl t).run s),
      inv y.2 ∧ potential y.2 ≤ potential s + (if p t then 1 else 0))
    (oa : OracleComp spec α) (k : Nat) (bound : oa.IsQueryBoundP p k) (s : σ) (hs : inv s) :
    ∀ y ∈ support ((simulateQ impl oa).run s), inv y.2 ∧ potential y.2 ≤ potential s + k := by
  induction oa using OracleComp.inductionOn generalizing s k with
  | pure x =>
    intro y hy
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
    subst hy
    exact ⟨hs, Nat.le_add_right _ _⟩
  | query_bind t oa ih =>
    intro y hy
    rw [isQueryBoundP_query_bind_iff] at bound
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, mem_support_bind_iff] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    obtain ⟨i1, f1⟩ := step t s hs x hx
    obtain ⟨i2, f2⟩ := ih x.1 _ (bound.2 x.1) x.2 i1 y hyx
    refine ⟨i2, ?_⟩
    by_cases marked : p t
    · simp only [marked, ite_true] at f1 f2
      have positive : 0 < k := by
        rcases bound.1 with unmarked | positive
        · exact absurd marked unmarked
        · exact positive
      omega
    · simp only [marked, ite_false] at f1 f2
      omega

/-- A decorated handler whose decoration is constant on every query runs the plain handler with the decoration untouched. -/
theorem count_simulate_const {ι ι' σ L α : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (decorated : QueryImpl spec (StateT (σ × L) (OracleComp spec')))
    (plain : QueryImpl spec (StateT σ (OracleComp spec')))
    (same : ∀ t s, (decorated t).run s = (fun r => (r.1, (r.2, s.2))) <$> (plain t).run s.1)
    (oa : OracleComp spec α) (s : σ × L) :
    (simulateQ decorated oa).run s = (fun r => (r.1, (r.2, s.2))) <$> (simulateQ plain oa).run s.1 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, same, bind_map_left, map_bind]
    exact bind_congr fun r => ih r.1 (r.2, s.2)

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- World coins never leave the support of the coin computation. -/
theorem count_coins_support {α : Type} (work : ProbComp α) (y : α)
    (mem : y ∈ support (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins (n := n) work)) :
    y ∈ support work :=
  count_support_simulate _ work mem

/-! ## Phase of the early KEM provider -/

/-- The early provider phase has been set. -/
def Flipped (e : State n mlSource KemSK P) : Prop := e.provider.2.isSome = true

/-- The early provider phase never returns to `none`. -/
def Mono (before after : State n mlSource KemSK P) : Prop := Flipped before → Flipped after

theorem mono_refl (e : State n mlSource KemSK P) : Mono e e := fun flipped => flipped

theorem mono_trans (a b c : State n mlSource KemSK P) (first : Mono a b) (second : Mono b c) : Mono a c :=
  fun flipped => second (first flipped)

section Early
variable {ι : Type} {base : OracleSpec ι}

/-- The early provider never clears its phase. -/
theorem early_mono (baseImpl : QueryImpl base ProbComp)
    (kem : PqxdhKemIndCca.MlKemScheme (baseSpec := base) (SK := KemSK)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : RegistrationNativeSecretWordKemProvider.State KemSK) (y)
    (mem : y ∈ support ((RegistrationNativeSecretWordKemEarly.early baseImpl kem selected pairs publicKey challenge query).run before))
    (flipped : before.2.isSome = true) : y.2.2.isSome = true := by
  rcases before with ⟨pool, phase⟩
  cases phase with
  | none => cases flipped
  | some ciphertext =>
    rcases query with (query | key) | (query | key)
    all_goals simp only [StateT.run, RegistrationNativeSecretWordKemEarly.early] at mem
    all_goals (try simp only [RegistrationNativeSecretWordKemProvider.ordinary, StateT.run] at mem)
    all_goals rw [support_map] at mem
    all_goals obtain ⟨r, -, rfl⟩ := mem
    all_goals rfl

/-- An atom encapsulation word of the early provider is produced only while setting the phase. -/
theorem early_atom (baseImpl : QueryImpl base ProbComp)
    (kem : PqxdhKemIndCca.MlKemScheme (baseSpec := base) (SK := KemSK)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (key : PqxdhKemIndCca.MlKem768PublicKey)
    (before : RegistrationNativeSecretWordKemProvider.State KemSK) (y)
    (mem : y ∈ support ((RegistrationNativeSecretWordKemEarly.early baseImpl kem selected pairs publicKey challenge
      (.inr (.inr key))).run before))
    (atom : y.1.2 = .atom) : before.2 = none ∧ y.2.2.isSome = true := by
  rcases before with ⟨pool, phase⟩
  cases phase with
  | none =>
    refine ⟨rfl, ?_⟩
    simp only [StateT.run, RegistrationNativeSecretWordKemEarly.early, mem_support_bind_iff] at mem
    obtain ⟨_, -, mem⟩ := mem
    split at mem
    · simp only [pure_bind, mem_support_pure_iff] at mem
      subst mem
      rfl
    · simp only [mem_support_bind_iff, mem_support_pure_iff] at mem
      obtain ⟨_, -, rfl⟩ := mem
      rfl
  | some ciphertext =>
    simp only [StateT.run, RegistrationNativeSecretWordKemEarly.early, RegistrationNativeSecretWordKemProvider.ordinary,
      support_map] at mem
    obtain ⟨r, -, rfl⟩ := mem
    cases atom

end Early

/-! ## Presence leaf -/

-- The statement's term depth exceeds the default recursion limit of the declaration linters.
set_option maxRecDepth 4096 in
/-- The World presence leaf either keeps the state (refusal) or remembers its key, and reports presence exactly on remembering. -/
theorem world_receive_shape (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (result : Bool × State n mlSource KemSK P)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive
      source hmac selected).run before)) :
    result = (false, before) ∨ ∃ output, result =
      (true, remember (RegistrationNativePlatformPublicAdapterArchivalRootReference.key selected.1 selected.2) output before) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive at supported
  simp only [StateT.run] at supported
  split at supported
  · split at supported
    · rw [mem_support_pure_iff] at supported
      exact Or.inr ⟨_, supported⟩
    · rw [support_map] at supported
      obtain ⟨output, _called, rfl⟩ := supported
      exact Or.inr ⟨output, rfl⟩
  · rw [mem_support_pure_iff] at supported
    exact Or.inl supported


/-! ## Bounded driver -/

/-- The word an agreement reply hands to the next driver frame: the KEM word of an encapsulation or decapsulation reply. -/
def replyWord : (query : Old.Domain) → Old.Range query → Option Word
  | (.encapsulate _, _), reply => match reply with
    | .Some (_, word) => some word
    | .None => none
  | (.decapsulate _, _), reply => match reply with
    | .Some word => some word
    | .None => none
  | _, _ => none

theorem replyWord_encapsulate (request : core.option.Option (Std.Array U8 1184#usize)) (word : Word)
    (ciphertext : Std.Array U8 1088#usize) (next : Word) :
    replyWord (.encapsulate request, word) (.Some (ciphertext, next)) = some next := rfl

theorem replyWord_decapsulate (request : core.option.Option (Std.Array U8 1088#usize)) (word : Word) (next : Word) :
    replyWord (.decapsulate request, word) (.Some next) = some next := rfl

theorem key_word (pending : agreement.RootKdfPending) (word : Word) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReference.key pending word).word = word := rfl

theorem advance_word (word : Word) (result : RustM agreement.AgreementEffect)
    (next : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (advanced : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word result = .ok next) :
    next.word = word := by
  cases result with
  | ok skeleton =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance] at advanced
    cases advanced
    rfl
  | fail error => cases advanced
  | div => cases advanced

section Drive
variable (other : QueryImpl Old (StateT (State n mlSource KemSK P) (Env n)))
variable (Inv : State n mlSource KemSK P → Prop) (Good : Word → State n mlSource KemSK P → Prop)

/-- An agreement interpreter keeps the live store and the in-flight list, never clears the provider phase, keeps `Inv`, and every KEM word it returns is `Good`. -/
def OldStep : Prop :=
  ∀ query s, Inv s → ∀ y ∈ support ((other query).run s),
    y.2.front = s.front ∧ y.2.inFlight = s.inFlight ∧ Mono s y.2 ∧ Inv y.2 ∧
      ∀ word, replyWord query y.1 = some word → Good word y.2

/-- `Good` survives every later state reached without clearing the phase. -/
def GoodStable : Prop := ∀ word s s', Mono s s' → Good word s → Good word s'

/-- One agreement step keeps the store and in-flight list, and its next frame carries a `Good` word. -/
theorem world_step (hold : OldStep other Inv Good) (stable : GoodStable Good)
    (frame : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) (s : State n mlSource KemSK P)
    (hinv : Inv s) (hgood : Good frame.word s) :
    ∀ y ∈ support ((simulateQ other (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame)).run s),
      y.2.front = s.front ∧ y.2.inFlight = s.inFlight ∧ Mono s y.2 ∧ Inv y.2 ∧
        ∀ next, y.1 = .ok next → Good next.word y.2 := by
  intro y hy
  rcases frame with ⟨skeleton, word⟩
  cases skeleton
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith] at hy
  all_goals first
    | (simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
       subst hy
       exact ⟨rfl, rfl, mono_refl s, hinv, fun next same => by cases same; exact hgood⟩)
    | (split at hy
       · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
         subst hy
         exact ⟨rfl, rfl, mono_refl s, hinv, fun next same => by cases same⟩
       · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
         subst hy
         exact ⟨rfl, rfl, mono_refl s, hinv, fun next same => by cases same⟩
       · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hy
         obtain ⟨r, hr, hy⟩ := hy
         obtain ⟨front, flight, mono, inv, words⟩ := hold _ s hinv r hr
         first
           | (simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
              subst hy
              refine ⟨front, flight, mono, inv, fun next same => ?_⟩
              rw [advance_word _ _ next same]
              exact stable _ _ _ mono hgood)
           | (split at hy
              all_goals simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
              all_goals subst hy
              all_goals refine ⟨front, flight, mono, inv, fun next same => ?_⟩
              all_goals rw [advance_word _ _ next same]
              all_goals first
                | exact stable _ _ _ mono hgood
                | (rename_i chosen
                   apply words
                   rw [chosen]
                   first
                     | exact replyWord_encapsulate _ _ _ _
                     | exact replyWord_decapsulate _ _ _)))

theorem old_lift_simulate {α : Type} (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (work : OracleComp Old α) :
    simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac other)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift work) =
      simulateQ other work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift, simulateQ_spec_query]
  rfl

/-- A bounded driver run keeps the live store, prepends at most one key, whose word is `Good`, and roots every completed reference in the in-flight list. -/
theorem world_drive (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (hold : OldStep other Inv Good) (stable : GoodStable Good)
    (remembered : ∀ key output s, Inv s → Inv (remember key output s)) :
    ∀ (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) (s : State n mlSource KemSK P),
      Inv s → Good frame.word s →
      ∀ y ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac other)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run s),
        y.2.front = s.front ∧ Mono s y.2 ∧ Inv y.2 ∧
          (y.2.inFlight = s.inFlight ∨ ∃ key, y.2.inFlight = key :: s.inFlight ∧ Good key.word y.2) ∧
          FlightOutcomeRooted y.2 y.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro frame s hinv _ y hy
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
    subst hy
    exact ⟨rfl, mono_refl s, hinv, Or.inl rfl, trivial⟩
  | succ fuel ih =>
    intro frame s hinv hgood y hy
    rcases frame with ⟨phase, word⟩
    cases phase
    case RootKdf original =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
        simulateQ_map, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler, StateT.run_map,
        support_map] at hy
      obtain ⟨middle, hmiddle, same⟩ := hy
      obtain ⟨actual, called, rfl⟩ := hmiddle
      subst same
      rcases world_receive_shape source hmac _ s actual called with refused | ⟨output, received⟩
      · subst refused
        refine ⟨rfl, mono_refl s, hinv, Or.inl rfl, ?_⟩
        change FlightRooted s (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume _ word false)
        cases candidate : (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original
            RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero).candidate <;>
          simp only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume,
            Bool.false_eq_true, ite_false, candidate, FlightRooted]
      · subst received
        refine ⟨rfl, fun flipped => flipped, remembered _ _ _ hinv, Or.inr ⟨_, rfl, by
          rw [key_word]; exact stable word s _ (fun flipped => flipped) hgood⟩, ?_⟩
        change FlightRooted (remember _ output s) (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume _ word true)
        cases candidate : (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original
            RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero).candidate <;>
          simp only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume, ite_true, candidate,
            FlightRooted, remember, List.mem_cons_self]
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff, old_lift_simulate] at hy
      obtain ⟨⟨reply, middle⟩, called, rest⟩ := hy
      obtain ⟨front, flight, mono, inv, words⟩ := world_step other Inv Good hold stable _ s hinv hgood _ called
      cases reply with
      | ok next =>
        obtain ⟨front', mono', inv', flight', rooted⟩ := ih next middle inv (words next rfl) y rest
        refine ⟨front'.trans front, mono_trans _ _ _ mono mono', inv', ?_, rooted⟩
        rcases flight' with same | ⟨key, grown, good⟩
        · exact Or.inl (same.trans flight)
        · exact Or.inr ⟨key, grown.trans (by rw [flight]), good⟩
      | fail error =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        subst rest
        exact ⟨front, mono, inv, Or.inl flight, trivial⟩
      | div =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        subst rest
        exact ⟨front, mono, inv, Or.inl flight, trivial⟩

end Drive


/-! ## Accept -/

/-- One Accept callback prepends at most one key; an atom key only together with setting the provider phase. -/
def Once (before after : State n mlSource KemSK P) : Prop :=
  after.inFlight = before.inFlight ∨
    ∃ key, after.inFlight = key :: before.inFlight ∧ (key.word = .atom → before.provider.2 = none ∧ Flipped after)

/-- The Accept frame: live references stay received, the phase is never cleared, and `Once`. -/
def AcceptPost (before after : State n mlSource KemSK P) : Prop :=
  FlightRefs after ∧ Mono before after ∧ Once before after

/-- Live store, in-flight list and provider unchanged. -/
def Calm (before after : State n mlSource KemSK P) : Prop :=
  after.front = before.front ∧ after.inFlight = before.inFlight ∧ after.provider = before.provider

theorem accept_post_refl (s : State n mlSource KemSK P) (prior : FlightRefs s) : AcceptPost s s :=
  ⟨prior, mono_refl s, Or.inl rfl⟩

theorem calm_refs (before after : State n mlSource KemSK P) (calm : Calm before after) (prior : FlightRefs before) :
    FlightRefs after := by
  intro ready present
  rw [calm.2.1]
  exact prior ready (calm.1 ▸ present)

theorem accept_post_calm (before middle after : State n mlSource KemSK P) (calm : Calm before middle)
    (post : AcceptPost middle after) : AcceptPost before after := by
  obtain ⟨front, flight, provider⟩ := calm
  refine ⟨post.1, fun flipped => post.2.1 (by unfold Flipped at flipped ⊢; rw [provider]; exact flipped), ?_⟩
  rcases post.2.2 with same | ⟨key, grown, atom⟩
  · exact Or.inl (same.trans flight)
  · exact Or.inr ⟨key, grown.trans (by rw [flight]), fun word => by rw [← provider]; exact atom word⟩

/-- The Accept word property relative to the callback start: an atom word only after the phase was set during the callback. -/
def AtomFlip (start : State n mlSource KemSK P) (word : Word) (s : State n mlSource KemSK P) : Prop :=
  word = .atom → start.provider.2 = none ∧ Flipped s

theorem atomFlip_stable (start : State n mlSource KemSK P) : GoodStable (AtomFlip start) :=
  fun _ _ _ mono good atom => ⟨(good atom).1, mono (good atom).2⟩

section Accept
variable {ι : Type} {base : OracleSpec ι}

/-- The Server Word primitive routing never clears the provider phase. -/
theorem kernel_tail_mono (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail setup checks
      representation seed selected pairs publicKey challenge exposed query).run before))
    (flipped : before.provider.2.isSome = true) : y.2.provider.2.isSome = true := by
  rcases query with (query | query | key) | request
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, StateT.run,
      support_map] at mem
    obtain ⟨r, -, rfl⟩ := mem
    exact flipped
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, StateT.run,
      support_map] at mem
    obtain ⟨r, called, rfl⟩ := mem
    exact early_mono _ _ _ _ _ _ _ _ r called flipped
  · cases exposed
    · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, Bool.false_eq_true,
        ite_false, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at mem
      obtain ⟨r, -, rfl⟩ := mem
      exact flipped
    · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, ite_true,
        StateT.run, support_map] at mem
      obtain ⟨r, called, rfl⟩ := mem
      exact early_mono _ _ _ _ _ _ _ _ r called flipped
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, StateT.run_pure,
      mem_support_pure_iff] at mem
    subst mem
    exact flipped

theorem agreement_tail_run (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (query : Old.Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks representation seed
      selected pairs publicKey challenge exposed query).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail setup checks
        representation seed selected pairs publicKey challenge exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query)).run
        { before with world := { before.world with requests :=
          before.world.requests ++ RegistrationWorldAgreement.recorded query.1 } } := rfl

/-- The Server agreement on the tail never clears the provider phase, and returns an atom KEM word only when it sets the phase. -/
theorem server_tail_step (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (query : Old.Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks
      representation seed selected pairs publicKey challenge exposed query).run before)) :
    (before.provider.2.isSome = true → y.2.provider.2.isSome = true) ∧
      ∀ word, replyWord query y.1 = some word → word = .atom →
        before.provider.2 = none ∧ y.2.provider.2.isSome = true := by
  refine ⟨fun flipped => ?_, ?_⟩
  · rw [agreement_tail_run] at mem
    exact simulateQ_run_preserves_inv_of_query _ (fun t => t.provider.2.isSome = true)
      (fun q t prior r called => kernel_tail_mono setup checks representation seed selected pairs publicKey challenge exposed
        q t r called prior) _ _ flipped y mem
  · rcases query with ⟨request, current⟩
    cases request
    case encapsulate key =>
      cases key with
      | none =>
        rw [agreement_tail_run] at mem
        simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server, simulateQ_pure, StateT.run_pure,
          mem_support_pure_iff] at mem
        subst mem
        intro word reply
        cases reply
      | some key =>
        rw [agreement_tail_run] at mem
        simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server] at mem
        split at mem
        · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate, simulateQ_map,
            simulateQ_spec_query, StateT.run_map, support_map] at mem
          obtain ⟨r, called, rfl⟩ := mem
          intro word reply atom
          simp only [replyWord, Option.some.injEq] at reply
          subst reply
          cases exposed
          · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail,
              Bool.false_eq_true, ite_false, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at called
            obtain ⟨e, literal, rfl⟩ := called
            rw [support_map] at literal
            obtain ⟨z, -, rfl⟩ := literal
            simp at atom
          · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail, ite_true,
              StateT.run, support_map] at called
            obtain ⟨e, called, rfl⟩ := called
            exact early_atom _ _ _ _ _ _ _ _ e called atom
        · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at mem
          subst mem
          intro word reply
          cases reply
    case decapsulate ciphertext =>
      rw [agreement_tail_run] at mem
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff] at mem
      subst mem
      intro word reply
      cases reply
    all_goals intro word reply; cases reply

/-- The World Server agreement on the entry state is an `OldStep` for the atom-flip word property relative to a callback start. -/
theorem server_old_step (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (start : State n mlSource KemSK P) :
    OldStep (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation seed
          selected pairs publicKey challenge exposed))
      (Mono start) (AtomFlip start) := by
  intro query s hinv y mem
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld, StateT.run, support_map] at mem
  obtain ⟨r, called, rfl⟩ := mem
  have tailed := server_tail_step setup checks representation seed selected pairs publicKey challenge exposed query _ r
    (count_coins_support _ r called)
  refine ⟨rfl, rfl, tailed.1, mono_trans _ _ _ hinv tailed.1, fun word reply atom => ?_⟩
  obtain ⟨cleared, flipped⟩ := tailed.2 word reply atom
  refine ⟨?_, flipped⟩
  cases phase : start.provider.2 with
  | none => rfl
  | some ciphertext =>
    have set := hinv (by unfold Flipped; rw [phase]; rfl)
    unfold Flipped at set
    change s.provider.2 = none at cleared
    rw [cleared] at set
    cases set

end Accept


theorem refs_grow (before after : State n mlSource KemSK P) (prior : FlightRefs before) (front : after.front = before.front)
    (grown : ∀ key ∈ before.inFlight, key ∈ after.inFlight) : FlightRefs after := by
  intro ready present
  exact grown _ (prior ready (front ▸ present))

/-- Actual retention changes only the live store. -/
theorem retained_shape (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : State n mlSource KemSK P) (result : RustM (Option Nat) × State n mlSource KemSK P)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready).run before)) :
    result.2.inFlight = before.inFlight ∧ result.2.provider = before.provider := by
  cases actual : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain ready before with
  | ok returned =>
    rcases returned with ⟨handle, after⟩
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained, actual, StateT.run,
      mem_support_pure_iff] at supported
    subst supported
    cases stored : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready before.front <;>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retain, stored,
        reduceCtorEq] at actual
    rename_i value
    rcases value with ⟨index, front⟩
    simp only [RustM.ok.injEq, Prod.mk.injEq] at actual
    obtain ⟨-, rfl⟩ := actual
    exact ⟨rfl, rfl⟩
  | fail error | div =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained, actual, StateT.run,
      mem_support_pure_iff] at supported
    subst supported
    exact ⟨rfl, rfl⟩

section Current
variable {ι : Type} {base : OracleSpec ι}
variable (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
variable (old : QueryImpl Old (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (Env n)))
variable (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)

/-- A tail agreement interpreter whose entry lift is an `OldStep` for the atom-flip property from every callback start. -/
def ServerOld : Prop :=
  ∀ start : State n mlSource KemSK P,
    OldStep (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old) (Mono start) (AtomFlip start)

theorem server_old (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) :
    ServerOld (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation seed
        selected pairs publicKey challenge exposed) :=
  server_old_step setup checks representation seed selected pairs publicKey challenge exposed

/-- Every World Current side query keeps the live store, the in-flight list and the provider. -/
theorem world_side_calm (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request)
    (before : State n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side crypto verify
      reserveRegistration request).run before)) : Calm before y.2 := by
  cases request
  all_goals simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run,
    support_map, mem_support_pure_iff] at mem
  case view | tick | pin =>
    subst mem
    exact ⟨rfl, rfl, rfl⟩
  case authenticate | reserve =>
    obtain ⟨r, -, rfl⟩ := mem
    exact ⟨rfl, rfl, rfl⟩

local notation "H" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler source hmac old crypto
  verify reserveRegistration

theorem world_boundary_then {β : Type} (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request)
    (next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range request →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec β)
    (s : State n mlSource KemSK P) (prior : FlightRefs s)
    (rest : ∀ r (middle : State n mlSource KemSK P), Calm s middle → FlightRefs middle →
      ∀ y ∈ support ((simulateQ H (next r)).run middle), AcceptPost middle y.2) :
    ∀ y ∈ support ((simulateQ H (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary request >>= next)).run s),
      AcceptPost s y.2 := by
  intro y hy
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler] at hy
  obtain ⟨⟨r, middle⟩, called, hy⟩ := hy
  have calm := world_side_calm crypto verify reserveRegistration request s _ called
  exact accept_post_calm s middle y.2 calm (rest r middle calm (calm_refs s middle calm prior) y hy)

theorem world_pure_post {β : Type} (value : β) (s : State n mlSource KemSK P) (prior : FlightRefs s) :
    ∀ y ∈ support ((simulateQ H (pure value : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec β)).run s),
      AcceptPost s y.2 := by
  intro y hy
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
  subst hy
  exact accept_post_refl s prior

/-- The Retain client under the World Accept handler: one driver run, then actual retention of a completed Server reference. -/
theorem world_retain_client (hold : ServerOld old) (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (s : State n mlSource KemSK P) (prior : FlightRefs s) :
    ∀ y ∈ support ((simulateQ H (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated))).run s),
      AcceptPost s y.2 := by
  intro y hy
  rw [← QueryImpl.simulateQ_compose] at hy
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hy
  obtain ⟨⟨outcome, middle⟩, driven, rest⟩ := hy
  rw [← QueryImpl.simulateQ_compose] at driven
  have lifted : (H ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift) ∘ₛ
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift =
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld old) := by
    funext query
    rcases query with query | query
    all_goals simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift, simulateQ_spec_query]
    all_goals rfl
  rw [lifted] at driven
  have drove : middle.front = s.front ∧ Mono s middle ∧ Mono s middle ∧
      (middle.inFlight = s.inFlight ∨ ∃ key, middle.inFlight = key :: s.inFlight ∧ AtomFlip s key.word middle) ∧
      FlightOutcomeRooted middle outcome := by
    unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission at driven
    split at driven
    · exact world_drive _ (Mono s) (AtomFlip s) source hmac (hold s) (atomFlip_stable s)
        (fun _ _ _ mono flipped => mono flipped) 9 _ s (mono_refl s) (fun atom => by cases atom) _ driven
    all_goals
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at driven
      cases driven
      exact ⟨rfl, mono_refl s, mono_refl s, Or.inl rfl, trivial⟩
  obtain ⟨front, mono, -, flight, rooted⟩ := drove
  have refs : FlightRefs middle := refs_grow s middle prior front (by
    rcases flight with same | ⟨key, grown, -⟩
    · intro key present; rw [same]; exact present
    · intro other present; rw [grown]; exact List.mem_cons_of_mem _ present)
  have once : Once s middle := by
    rcases flight with same | ⟨key, grown, atom⟩
    · exact Or.inl same
    · exact Or.inr ⟨key, grown, atom⟩
  have settled : ∀ value, ∀ z ∈ support ((simulateQ ((H ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift))
      (pure value : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec (RustM (Option Nat)))).run middle),
      AcceptPost s z.2 := by
    intro value z hz
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst hz
    exact ⟨refs, mono, once⟩
  cases outcome with
  | ok value =>
    cases value with
    | native frame => exact settled _ y (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)
    | completed word completion =>
      cases completion with
      | server ready =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish, simulateQ_spec_query,
          QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift,
          RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler] at rest
        have retained := count_coins_support _ y rest
        have received : ready.reference ∈ middle.inFlight := rooted
        obtain ⟨sameFlight, sameProvider⟩ := retained_shape ready middle y retained
        refine ⟨retained_flight_refs middle ready refs received y retained, fun flipped => ?_, ?_⟩
        · have set := mono flipped
          unfold Flipped at set ⊢
          rw [sameProvider]
          exact set
        · rcases once with same | ⟨key, grown, atom⟩
          · exact Or.inl (sameFlight.trans same)
          · refine Or.inr ⟨key, sameFlight.trans grown, fun word => ⟨(atom word).1, ?_⟩⟩
            have set := (atom word).2
            unfold Flipped at set ⊢
            rw [sameProvider]
            exact set
      | rejected reason => exact settled _ y (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)
      | beacon ready => exact settled _ y (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)
  | fail error => exact settled _ y (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)
  | div => exact settled _ y (by simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish] using rest)


theorem world_begin (hold : ServerOld old) (authenticated : registration.AuthenticatedInit)
    (s : State n mlSource KemSK P) (prior : FlightRefs s) :
    ∀ y ∈ support ((simulateQ H (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated)).run s),
      AcceptPost s y.2 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin
  refine world_boundary_then source hmac old crypto verify reserveRegistration _ _ s prior ?_
  intro view middle _ refs
  split
  · exact world_pure_post source hmac old crypto verify reserveRegistration _ middle refs
  · exact world_retain_client source hmac old crypto verify reserveRegistration hold _ _ _ middle refs

theorem world_after_authentication (hold : ServerOld old) (authenticated : registration.AuthenticatedInit)
    (s : State n mlSource KemSK P) (prior : FlightRefs s) :
    ∀ y ∈ support ((simulateQ H
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)).run s),
      AcceptPost s y.2 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication
  refine world_boundary_then source hmac old crypto verify reserveRegistration _ _ s prior ?_
  intro view middle _ refs
  split
  · exact world_pure_post source hmac old crypto verify reserveRegistration _ middle refs
  · refine world_boundary_then source hmac old crypto verify reserveRegistration _ _ middle refs ?_
    intro admitted after _ covered
    split
    · exact world_begin source hmac old crypto verify reserveRegistration hold authenticated after covered
    · exact world_pure_post source hmac old crypto verify reserveRegistration _ after covered

theorem world_after_pin (hold : ServerOld old) (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) (s : State n mlSource KemSK P) (prior : FlightRefs s) :
    ∀ y ∈ support ((simulateQ H
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)).run s),
      AcceptPost s y.2 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin
  split
  · exact world_pure_post source hmac old crypto verify reserveRegistration _ s prior
  · exact world_pure_post source hmac old crypto verify reserveRegistration _ s prior
  · exact world_pure_post source hmac old crypto verify reserveRegistration _ s prior
  · refine world_boundary_then source hmac old crypto verify reserveRegistration _ _ s prior ?_
    intro checked middle _ refs
    split
    · exact world_pure_post source hmac old crypto verify reserveRegistration _ middle refs
    · exact world_pure_post source hmac old crypto verify reserveRegistration _ middle refs
    · exact world_after_authentication source hmac old crypto verify reserveRegistration hold _ middle refs
    · exact world_pure_post source hmac old crypto verify reserveRegistration _ middle refs

/-- The complete World Accept callback: live references stay received, the provider phase is never cleared, and at most one key is prepended, an atom key only together with setting the phase. -/
theorem world_accept_step (hold : ServerOld old) (packet : registration.InitPacket)
    (s : State n mlSource KemSK P) (prior : FlightRefs s) :
    ∀ y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept source hmac old crypto verify
      reserveRegistration packet).run s), AcceptPost s y.2 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
  refine world_boundary_then source hmac old crypto verify reserveRegistration _ _ s prior ?_
  intro ticked middle _ refs
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept
  refine world_boundary_then source hmac old crypto verify reserveRegistration _ _ middle refs ?_
  intro pin after _ covered
  exact world_after_pin source hmac old crypto verify reserveRegistration hold packet pin after covered

end Current


/-! ## Finish -/

section Finish
variable {ι : Type} {base : OracleSpec ι}
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (leave)

/-- The Beacon Word primitive routing never clears the provider phase. -/
theorem kernel_beacon_mono (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : Tail n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon setup selected pairs publicKey challenge exposed owner oneTime query).run before))
    (flipped : before.provider.2.isSome = true) : y.2.provider.2.isSome = true := by
  rcases query with (query | query | key) | request
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at mem
    obtain ⟨r, -, rfl⟩ := mem
    exact flipped
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal, StateT.run] at mem
    have inner := count_coins_support _ y mem
    rw [support_map] at inner
    obtain ⟨r, called, rfl⟩ := inner
    exact early_mono _ _ _ _ _ _ _ _ r called flipped
  · cases exposed
    · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon, Bool.false_eq_true, ite_false, StateT.run_lift, mem_support_bind_iff,
        mem_support_pure_iff] at mem
      obtain ⟨r, -, rfl⟩ := mem
      exact flipped
    · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon, ite_true, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal, StateT.run] at mem
      have inner := count_coins_support _ y mem
      rw [support_map] at inner
      obtain ⟨r, called, rfl⟩ := inner
      exact early_mono _ _ _ _ _ _ _ _ r called flipped
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon, StateT.run_pure, mem_support_pure_iff] at mem
    subst mem
    exact flipped

/-- A Beacon agreement interpreter whose entry lift is an `OldStep` with trivial invariant and word property. -/
def BeaconOld (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
    QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n))) : Prop :=
  ∀ owner oneTime, OldStep (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld (old owner oneTime)) (fun _ => True) (fun _ _ => True)

theorem beacon_old (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool) :
    BeaconOld (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey challenge exposed) := by
  intro owner oneTime query s _ y mem
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld, StateT.run, support_map] at mem
  obtain ⟨r, called, rfl⟩ := mem
  refine ⟨rfl, rfl, fun flipped => ?_, trivial, fun _ _ => trivial⟩
  change r ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon setup selected pairs publicKey challenge exposed owner oneTime)
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run _) at called
  refine simulateQ_run_preserves_inv_of_query _ (fun t => t.provider.2.isSome = true)
    (fun q t prior z hz => kernel_beacon_mono setup selected pairs publicKey challenge exposed owner oneTime q t z hz prior)
    _ _ ?_ r called
  exact flipped

theorem run_frontend_provider {Value : Type} (slot : Option (PqxdhRecordLiftInterface.Slot n))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend n KemSK mlSource Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work) (before : Tail n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend slot work quiet).run before)) : y.2.provider = before.provider := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend, StateT.run, support_map] at mem
  obtain ⟨r, -, rfl⟩ := mem
  rfl

theorem prepare_tail_provider (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (packet : Option registration.ResponsePacket) (before : Tail n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail (P := P) setup index packet).run before)) : y.2.provider = before.provider := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.prepareTail, StateT.run_bind, StateT.run_get, pure_bind] at mem
  split at mem
  · simp only [StateT.run_pure, mem_support_pure_iff] at mem
    subst mem
    rfl
  · split at mem
    · split at mem
      · simp only [StateT.run_pure, mem_support_pure_iff] at mem
        subst mem
        rfl
      · simp only [StateT.run_pure, mem_support_pure_iff] at mem
        subst mem
        rfl
      · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.activeTail, StateT.run_bind, mem_support_bind_iff] at mem
        obtain ⟨r, called, mem⟩ := mem
        have first := run_frontend_provider _ _ _ _ r called
        rw [← first]
        unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceTail at mem
        split at mem
        all_goals first
          | (simp only [StateT.run_pure, mem_support_pure_iff] at mem
             subst mem
             rfl)
          | (simp only [StateT.run_map, support_map] at mem
             obtain ⟨z, called, rfl⟩ := mem
             exact run_frontend_provider _ _ _ _ z called)
    all_goals
      simp only [StateT.run_pure, mem_support_pure_iff] at mem
      subst mem
      rfl

/-- Anchoring depends on the in-flight list only. -/
theorem anchored_same (before after : State n mlSource KemSK P) (install : Install n)
    (same : after.inFlight = before.inFlight) (anchored : Anchored before install) : Anchored after install :=
  anchored_grows before after install ⟨[], by rw [same, List.nil_append]⟩ anchored

/-- The Finish frame on the decorated state: live store unchanged, phase never cleared, at most one key prepended, and the log anchored at the result. -/
def FinishPost (before after : State n mlSource KemSK P × Log n) : Prop :=
  after.1.front = before.1.front ∧ Mono before.1 after.1 ∧
    (after.1.inFlight = before.1.inFlight ∨ ∃ key, after.1.inFlight = key :: before.1.inFlight) ∧
    ∀ install ∈ after.2, Anchored after.1 install

/-- The decorated World Finish callback (`ghostFinish`): the driver prepends at most one key, and the ready query logs a completed Beacon reference only after its presence receipt, so the whole log stays anchored (STEP-G open item 1). -/
theorem ghost_finish_step (hmac : HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl Old (StateT (Tail n mlSource KemSK P) (Env n)))
    (hold : BeaconOld old) (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (s : State n mlSource KemSK P × Log n)
    (anchored : ∀ install ∈ s.2, Anchored s.1 install) :
    ∀ y ∈ support ((ghostFinish hmac old setup wire index packet).run s), FinishPost s y.2 := by
  intro y hy
  unfold ghostFinish at hy
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨⟨prepared, middle⟩, prepped, rest⟩ := hy
  simp only [liftM, simulateQ_spec_query, ghostFinishHandler, tap, StateT.run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler,
    Functor.map_map, support_map] at prepped
  obtain ⟨r, prepTail, same⟩ := prepped
  rcases r with ⟨prep, tailState⟩
  cases same
  have noteLeft : finishNote index s.1 (Sum.inl ()) s.2 = s.2 := rfl
  rw [noteLeft] at rest
  have provider := prepare_tail_provider setup index packet _ _ prepTail
  have midMono : Mono s.1 (leave tailLens s.1 tailState) := fun flipped => by
    unfold Flipped at flipped ⊢
    change tailState.provider.2.isSome = true
    rw [provider]
    exact flipped
  have midAnchored : ∀ install ∈ s.2, Anchored (leave tailLens s.1 tailState) install :=
    fun install mem => anchored_same s.1 _ install rfl (anchored install mem)
  cases prep with
  | finished result =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
    subst rest
    exact ⟨rfl, midMono, Or.inl rfl, midAnchored⟩
  | authenticated owner oneTime authenticated =>
    rw [← QueryImpl.simulateQ_compose] at rest
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at rest
    obtain ⟨⟨outcome, after⟩, driven, last⟩ := rest
    have constant := count_simulate_const
      ((ghostFinishHandler hmac old setup wire index packet ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime) ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source hmac (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld (old owner oneTime)))
      (fun query state => by
        simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift, simulateQ_spec_query]
        rfl)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated) (leave tailLens s.1 tailState, s.2)
    rw [← QueryImpl.simulateQ_compose, constant] at driven
    rw [support_map] at driven
    obtain ⟨z, drove, same⟩ := driven
    cases same
    have facts : z.2.front = (leave tailLens s.1 tailState).front ∧ Mono (leave tailLens s.1 tailState) z.2 ∧
        (z.2.inFlight = (leave tailLens s.1 tailState).inFlight ∨ ∃ key, z.2.inFlight = key :: (leave tailLens s.1 tailState).inFlight) ∧
        FlightOutcomeRooted z.2 z.1 := by
      unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission at drove
      split at drove
      · obtain ⟨front, mono, -, flight, rooted⟩ := world_drive _ (fun _ => True) (fun _ _ => True) setup.source hmac
          (hold owner oneTime) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) 9 _ _ trivial trivial z drove
        refine ⟨front, mono, ?_, rooted⟩
        rcases flight with same | ⟨key, grown, -⟩
        · exact Or.inl same
        · exact Or.inr ⟨key, grown⟩
      all_goals
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at drove
        subst drove
        exact ⟨rfl, mono_refl _, Or.inl rfl, trivial⟩
    obtain ⟨front, mono, flight, rooted⟩ := facts
    have grown : Grows (leave tailLens s.1 tailState) z.2 := by
      rcases flight with same | ⟨key, grown⟩
      · exact ⟨[], by rw [same, List.nil_append]⟩
      · exact ⟨[key], by rw [grown, List.singleton_append]⟩
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish, simulateQ_spec_query, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift, ghostFinishHandler, tap,
      StateT.run, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.finishHandler, Functor.map_map, support_map] at last
    obtain ⟨w, posted, same⟩ := last
    cases same
    have postProvider : w.2.provider = z.2.provider := run_frontend_provider _ _ _ _ w posted
    refine ⟨front, fun flipped => ?_, ?_, ?_⟩
    · have set := mono (midMono flipped)
      unfold Flipped at set ⊢
      change w.2.provider.2.isSome = true
      rw [postProvider]
      exact set
    · rcases flight with same | ⟨key, grown⟩
      · exact Or.inl same
      · exact Or.inr ⟨key, grown⟩
    · intro install mem
      have older : ∀ install ∈ s.2, Anchored (leave tailLens z.2 w.2) install := fun install mem =>
        anchored_same z.2 _ install rfl (anchored_grows _ _ install grown (midAnchored install mem))
      change install ∈ finishNote index z.2 (.inr (owner, oneTime, .inr (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion z.1))) s.2 at mem
      have received : ∀ word ready, z.1 = .ok (.completed word (.beacon ready)) → ready.reference ∈ z.2.inFlight := by
        intro word ready found
        have rooted' := rooted
        rw [found] at rooted'
        exact rooted'
      cases outcome_cases : z.1 with
      | ok value =>
        rw [outcome_cases] at mem
        cases value with
        | native frame => exact older install mem
        | completed word completion =>
          cases completion with
          | beacon ready =>
            rcases finish_note_anchored index z.2 owner oneTime ready s.2 (received word ready outcome_cases) install mem with
              old | ⟨-, fresh⟩
            · exact older install old
            · exact anchored_same z.2 _ install rfl fresh
          | server ready => exact older install mem
          | rejected reason => exact older install mem
      | fail error =>
        rw [outcome_cases] at mem
        exact older install mem
      | div =>
        rw [outcome_cases] at mem
        exact older install mem

end Finish


/-! ## Build -/

/-- Taking a handle prepends at most the reference of the taken live token; under `FlightRefs` that reference was already received. -/
theorem take_received (handle : Nat) (before : State n mlSource KemSK P) (prior : FlightRefs before) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2.inFlight = before.inFlight ∨
      ∃ key, (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2.inFlight = key :: before.inFlight ∧ key ∈ before.inFlight := by
  cases found : before.front.sessions[handle]? with
  | none =>
    left
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, found]
  | some token =>
    cases token with
    | none =>
      left
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, found]
    | some ready =>
      right
      exact ⟨ready.reference, take_flight_receipt before handle ready found, prior ready (List.mem_of_getElem? found)⟩

section Build
variable {E ι : Type} {base : OracleSpec ι} [primitive : AdapterSealPrimitive.Operations]

theorem world_build_run (hide : State n mlSource KemSK P → Key → Option (PqxdhRecordLiftInterface.Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8)) (before : State n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build hide setup credential view failure allocation erased reservePeer helper writer hmac handle application).run before =
      (fun result => (result.1.1, { before with
          front := result.1.2
          world := { before.world with world := (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.localWorld before.world, result.2.1) }
          platform := result.2.2
          inFlight := (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2.inFlight })) <$>
        ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend hide setup.source view failure allocation erased reservePeer (RegistrationNativeMldsa.owned mlSource credential)
          helper writer hmac before handle application).run before.front).run (before.world.world.2, before.platform) := rfl

/-- The World Build callback consumes exactly its handle: the in-flight list follows the one-use take, the provider is unchanged, and live references stay received. -/
theorem world_build_step (hide : State n mlSource KemSK P → Key → Option (PqxdhRecordLiftInterface.Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8)) (before : State n mlSource KemSK P)
    (prior : FlightRefs before) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build hide setup credential view failure allocation erased reservePeer helper writer hmac handle
      application).run before)) :
    FlightRefs y.2 ∧ y.2.provider = before.provider ∧ y.2.inFlight = (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2.inFlight := by
  have framed := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_frame
    (fun request => StateT.lift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv request)) RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.pin (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reserve reservePeer) RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.present
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service hide setup.source view failure allocation erased helper (RegistrationNativeMldsa.owned mlSource credential)
      writer hmac before) handle application before.front
  rw [world_build_run] at mem
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend at mem
  rw [← framed, StateT.run_map, Functor.map_map, support_map] at mem
  obtain ⟨inner, -, rfl⟩ := mem
  refine ⟨fun ready present => ?_, rfl, rfl⟩
  exact take_flight_refs before handle prior ready present

end Build

/-! ## Quiet callbacks -/

section Quiet
variable {E ι : Type} {base : OracleSpec ι}
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet (Core entryCore entryPut QuietQuery)
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

theorem lift_state {σ α ι' : Type} {spec' : OracleSpec ι'} (work : OracleComp spec' α) (s : σ) (y : α × σ)
    (mem : y ∈ support ((StateT.lift work : StateT σ (OracleComp spec') α).run s)) : y.2 = s := by
  simp only [StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at mem
  obtain ⟨a, -, rfl⟩ := mem
  rfl

/-- Every quiet leaf never clears the provider phase. -/
theorem trusted_core_mono (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : Core n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore setup checks representation created selected pairs publicKey challenge query).run before))
    (flipped : before.provider.2.isSome = true) : y.2.provider.2.isSome = true := by
  rcases query with query | query | (query | key)
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at mem
    obtain ⟨r, -, rfl⟩ := mem
    exact flipped
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.primitiveCore, StateT.run, support_map] at mem
    obtain ⟨r, -, rfl⟩ := mem
    exact flipped
  · cases query with
    | create =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal, StateT.run] at mem
      have inner := count_coins_support _ y mem
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.providerCore, StateT.run,
        support_map] at inner
      obtain ⟨r, called, rfl⟩ := inner
      exact early_mono _ _ _ _ _ _ _ _ r called flipped
    | reveal handle =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal, StateT.run] at mem
      have inner := count_coins_support _ y mem
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.providerCore, StateT.run,
        support_map] at inner
      obtain ⟨r, called, rfl⟩ := inner
      exact early_mono _ _ _ _ _ _ _ _ r called flipped
    | decapsulate handle ciphertext =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore, StateT.run_pure, mem_support_pure_iff] at mem
      subst mem
      exact flipped
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore, StateT.run_pure, mem_support_pure_iff] at mem
    subst mem
    exact flipped

theorem bundle_core_mono (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (before : Core n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore setup checks representation created selected pairs publicKey challenge writer query).run before))
    (flipped : before.provider.2.isSome = true) : y.2.provider.2.isSome = true := by
  rcases query with query | query
  · exact trusted_core_mono setup checks representation created selected pairs publicKey challenge query before y mem flipped
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.writerCore, StateT.run, support_map] at mem
    obtain ⟨r, -, rfl⟩ := mem
    exact flipped

theorem core_block_mono {κ V R : Type} {spec : OracleSpec κ}
    (handler : QueryImpl spec (StateT (Core n mlSource KemSK P) (Env n)))
    (leaf : ∀ query before, ∀ y ∈ support ((handler query).run before),
      before.provider.2.isSome = true → y.2.provider.2.isSome = true)
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V) (finish : V → R)
    (before : Core n mlSource KemSK P) (y) (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock handler work finish).run before))
    (flipped : before.provider.2.isSome = true) : y.2.provider.2.isSome = true := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at mem
  obtain ⟨r, called, rfl⟩ := mem
  exact simulateQ_run_preserves_inv_of_query handler (fun c => c.provider.2.isSome = true)
    (fun query c prior z hz => leaf query c z hz prior) _ before flipped r called

/-- Every World quiet callback keeps the live store and the in-flight list and never clears the provider phase. -/
theorem world_quiet_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (rootFree : QuietQuery query)
    (before : State n mlSource KemSK P) (y)
    (mem : y ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet setup checks representation created selected pairs publicKey challenge writer query rootFree).run
      before)) :
    y.2.front = before.front ∧ y.2.inFlight = before.inFlight ∧ Mono before y.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run, support_map] at mem
  obtain ⟨c, called, rfl⟩ := mem
  refine ⟨rfl, rfl, fun flipped => ?_⟩
  change c.2.provider.2.isSome = true
  have start : (entryCore before).provider.2.isSome = true := flipped
  rcases query with (coin | command) | oversized
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore] at called
    rw [lift_state _ _ c called]
    exact start
  · cases command
    case create edPin mlPin keyId =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet] at called
      split at called
      · rw [StateT.run_map, support_map] at called
        obtain ⟨z, inner, rfl⟩ := called
        exact core_block_mono _ (fun q b z hz prior => trusted_core_mono setup checks representation created selected pairs
          publicKey challenge q b z hz prior) _ _ _ z inner start
      · rw [StateT.run_pure, mem_support_pure_iff] at called
        subst called
        exact start
    case bundle owner =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet] at called
      rw [StateT.run_map, support_map] at called
      obtain ⟨z, inner, rfl⟩ := called
      exact core_block_mono _ (fun q b z hz prior => bundle_core_mono setup checks representation created selected pairs
        publicKey challenge writer q b z hz prior) _ _ _ z inner start
    case accept | build | finish => exact False.elim rootFree
    case hash bytes =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore] at called
      rw [lift_state _ _ c called]
      exact start
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet, StateT.run_pure, mem_support_pure_iff] at called
      subst called
      exact start
  · cases oversized
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet, StateT.run_pure, mem_support_pure_iff] at called
      subst called
      exact start

end Quiet

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_support_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_support_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_potential

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_simulate_const' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_simulate_const

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_coins_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_coins_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Flipped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Flipped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.mono_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.mono_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.mono_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.mono_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.early_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.early_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.early_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.early_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_receive_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_receive_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.replyWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.replyWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.replyWord_encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.replyWord_encapsulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.replyWord_decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.replyWord_decapsulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.key_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.key_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.advance_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.advance_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.OldStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.OldStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.GoodStable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.GoodStable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.old_lift_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.old_lift_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Once' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Once

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AcceptPost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AcceptPost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Calm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Calm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accept_post_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accept_post_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.calm_refs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.calm_refs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accept_post_calm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accept_post_calm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AtomFlip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AtomFlip

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atomFlip_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atomFlip_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kernel_tail_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kernel_tail_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.agreement_tail_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.agreement_tail_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.server_tail_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.server_tail_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.server_old_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.server_old_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.refs_grow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.refs_grow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retained_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.retained_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ServerOld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ServerOld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.server_old' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.server_old

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_side_calm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_side_calm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_boundary_then' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_boundary_then

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_pure_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_pure_post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_retain_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_retain_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_begin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_begin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_after_authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_after_authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_after_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_after_pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_accept_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_accept_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kernel_beacon_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.kernel_beacon_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BeaconOld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.BeaconOld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.beacon_old' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.beacon_old

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.run_frontend_provider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.run_frontend_provider

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_tail_provider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_tail_provider

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.anchored_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.anchored_same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FinishPost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FinishPost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_finish_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_finish_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_received' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_received

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_build_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.lift_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.lift_state

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.trusted_core_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.trusted_core_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.bundle_core_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.bundle_core_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.core_block_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.core_block_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_quiet_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.world_quiet_step
