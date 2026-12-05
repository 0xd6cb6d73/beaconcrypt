-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocalCore
/-! Per-leaf commutation of the World-free Accept leaves and of the entry presence leaf (A-FA-16b, Accept part).

The entry Accept callback (`EntryCallbacksAccept.accept`) and its World-external mirror (`WorldInterpreterLeaves.accept`) run the same root-reference Current client under two leaf handlers. This module proves `Commutes`, `Input` and `KeepsPlaced` (`LaterDisclosureWorldCommuteLocalCore`) for every leaf of these handlers except the Init authentication leaf (`AcceptLocal`):

* the Current side requests `.view`, `.tick` and `.pin` (pure reads and the parsed-Accept tick; the dc5 stored pin is read purely from the frontend) and `.reserve` (platform reservation, whose coins are EnvEffects coins on the joint side and plain coins on the Codex side);
* replay-aware retention `EntryCallbacksState.retained`;
* the non-presence agreement leaves, for every tail interpreter that does not touch the record World and the record-request journal (`TailFree`); the concrete Server agreement interpreter `EntryCallbacksAccept.agreementTail` (request log, native conversion/generation/DH on the role backend, the early KEM provider for pool and encapsulation queries, literal encapsulation in non-exposed mode) is such an interpreter (`agreementTail_free`);
* the presence leaf: the executable entry leaf `EntryCallbacksMemo.receive` under the lazy uniform entry table against the World-external `WorldInterpreterLeaves.receive` with EnvEffects coins. Refusals keep the state; literal and cached atom keys are answered locally on both sides; an atom miss draws a fresh uniform 108-byte output on both sides (the lazy table misses exactly when the entry table misses, because the Codex cache of a joint state is its entry table) and records it in both the entry table and the cache.

`take_outer` records that the one-use handle take of Build is World-free. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal
open PqxdhSecretInputKdf (HmacSha512)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open PqxdhServerAuthKeySchedule (Output)
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (request key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State Entries lookup remember)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec leave)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail tail tailLens)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env worldOf withWorld placeholder liftLocal coins)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-! ## Pure and mapped local leaves -/

/-- A pure entry-state leaf that is World-free commutes. -/
theorem pure_commutes {α : Type} (f : State n mlSource KemSK P → α × State n mlSource KemSK P)
    (free : ∀ e o, f (withOuter e o) = ((f e).1, withOuter (f e).2 o)) :
    Commutes (n := n) (fun before => pure (f before)) (fun before => pure (f before)) := by
  rintro ⟨e, w⟩
  rw [jointRun_run, codexRun_run]
  change Prod.map id (maskJ ∘ joint) <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ PqxdhRecordLiftWorld.effects (pure (f e) : Env n _)).run w) =
    Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
      (pure (f (withOuter e (w, e.world.recordRequests, e.entries))) : OracleComp EntrySpec _)).run
        (OracleSpec.QueryCache.ofFn e.entries))
  have self : f e = ((f e).1, withOuter (f e).2 (outerOf e)) := free e (outerOf e)
  rw [free, self]
  simp only [simulateQ_pure, StateT.run_pure, map_pure]
  rfl

/-- A pure entry-state leaf that is World-free is input-congruent. -/
theorem pure_input {α : Type} (f : State n mlSource KemSK P → α × State n mlSource KemSK P)
    (free : ∀ e o, f (withOuter e o) = ((f e).1, withOuter (f e).2 o)) :
    Input (n := n) (fun before => (pure (f before) : OracleComp EntrySpec _)) := by
  rintro ⟨e, cache⟩
  rw [codexRun_run, codexRun_run]
  change Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
      (pure (f (withOuter e (maskW e.world.world.1, [], e.entries))) : OracleComp EntrySpec _)).run cache) =
    Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
      (pure (f e) : OracleComp EntrySpec _)).run cache)
  have self : f e = ((f e).1, withOuter (f e).2 (outerOf e)) := free e (outerOf e)
  rw [free, self]
  simp only [simulateQ_pure, StateT.run_pure, map_pure]
  change pure ((f e).1, (maskE (withOuter (withOuter (f e).2 (outerOf e)) (maskW e.world.world.1, [], e.entries)), cache)) =
    pure ((f e).1, (maskE (withOuter (f e).2 (outerOf e)), cache))
  rw [maskE_withOuter]
  rfl

/-- A pure entry-state leaf that is World-free keeps the placeholder. -/
theorem pure_placed {α : Type} (f : State n mlSource KemSK P → α × State n mlSource KemSK P)
    (free : ∀ e o, f (withOuter e o) = ((f e).1, withOuter (f e).2 o)) :
    KeepsPlaced (n := n) (fun before => pure (f before)) := by
  rintro ⟨e, w⟩ placed r reached
  rw [jointRun_run] at reached
  change r ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ PqxdhRecordLiftWorld.effects (pure (f e) : Env n _)).run w) at reached
  simp only [simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at reached
  subst reached
  change worldOf (f e).2 = placeholder
  have self : f e = ((f e).1, withOuter (f e).2 (outerOf e)) := free e (outerOf e)
  rw [self]
  exact placed

/-- A local leaf of the mapped shape: a coin computation on one coordinate, written back by an update. -/
def mapWork {α β γ : Type} (get : State n mlSource KemSK P → β) (work : β → ProbComp (α × γ))
    (update : State n mlSource KemSK P → γ → State n mlSource KemSK P) : StateT (State n mlSource KemSK P) ProbComp α :=
  fun before => (fun r => (r.1, update before r.2)) <$> work (get before)

theorem mapWork_free {α β γ : Type} (get : State n mlSource KemSK P → β) (work : β → ProbComp (α × γ))
    (update : State n mlSource KemSK P → γ → State n mlSource KemSK P)
    (kept : ∀ e o, get (withOuter e o) = get e) (written : ∀ e o value, update (withOuter e o) value = withOuter (update e value) o) :
    OuterFree (mapWork get work update) := by
  intro e o
  change (fun r => (r.1, update (withOuter e o) r.2)) <$> work (get (withOuter e o)) =
    (fun r => (r.1, withOuter r.2 o)) <$> ((fun r => (r.1, update e r.2)) <$> work (get e))
  rw [kept, Functor.map_map]
  congr 1
  funext r
  rw [written]

theorem mapWork_codex {α β γ : Type} (get : State n mlSource KemSK P → β) (work : β → ProbComp (α × γ))
    (update : State n mlSource KemSK P → γ → State n mlSource KemSK P) :
    (fun before => (fun r => (r.1, update before r.2)) <$> OracleComp.liftComp (work (get before)) EntrySpec :
      StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α) = codexLocal (mapWork get work update) := by
  funext before
  exact (OracleComp.liftComp_map _ _ _).symm

theorem mapWork_joint {α β γ : Type} (get : State n mlSource KemSK P → β) (work : β → ProbComp (α × γ))
    (update : State n mlSource KemSK P → γ → State n mlSource KemSK P) :
    (fun before => (fun r => (r.1, update before r.2)) <$> coins (n := n) (work (get before)) :
      StateT (State n mlSource KemSK P) (Env n) α) = liftLocal (mapWork get work update) := by
  funext before
  exact (simulateQ_map _ _ _).symm

/-! ## Tail frame -/

/-- The outer coordinates of a tail: the record World and the record-request journal. -/
abbrev TailOuter (n : Nat) := World n × List RegistrationWorldAgreement.RecordCall

/-- Replace the outer coordinates of a tail. -/
def withOuterT (t : Tail n mlSource KemSK P) (o : TailOuter n) : Tail n mlSource KemSK P :=
  { t with world := { t.world with world := (o.1, t.world.world.2), recordRequests := o.2 } }

/-- A tail computation (in any monad) that neither reads nor writes the record World and the record-request journal. -/
def TailFree {m : Type → Type} [Monad m] {α : Type} (work : StateT (Tail n mlSource KemSK P) m α) : Prop :=
  ∀ t o, work.run (withOuterT t o) = (fun r => (r.1, withOuterT r.2 o)) <$> work.run t

/-- Leafwise tail freedom gives tail freedom of every simulated program. -/
theorem tailFree_simulate {m : Type → Type} [Monad m] [LawfulMonad m] {κ α : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (StateT (Tail n mlSource KemSK P) m))
    (free : ∀ query, TailFree (impl query)) (work : OracleComp spec α) : TailFree (simulateQ impl work) := fun t o =>
  (OracleComp.map_run_simulateQ_eq_of_query_map_eq impl impl (fun t => withOuterT t o)
    (fun query s => (free query s o).symm) work t).symm

/-- A tail leaf of the mapped shape is tail-free when its read and write-back avoid the outer coordinates. -/
theorem tailFree_map {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type} (get : Tail n mlSource KemSK P → β)
    (work : β → m (α × γ))
    (update : Tail n mlSource KemSK P → γ → Tail n mlSource KemSK P)
    (kept : ∀ t o, get (withOuterT t o) = get t) (written : ∀ t o value, update (withOuterT t o) value = withOuterT (update t value) o) :
    TailFree (fun t => (fun r => (r.1, update t r.2)) <$> work (get t)) := by
  intro t o
  change (fun r => (r.1, update (withOuterT t o) r.2)) <$> work (get (withOuterT t o)) =
    (fun r => (r.1, withOuterT r.2 o)) <$> ((fun r => (r.1, update t r.2)) <$> work (get t))
  rw [kept, Functor.map_map]
  congr 1
  funext r
  rw [written]

/-- A lifted coin computation is tail-free. -/
theorem tailFree_lift {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (work : m α) : TailFree (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P)
    (StateT.lift work) := by
  intro t o
  simp only [StateT.run_lift, map_bind, map_pure]

/-- A pure tail leaf that keeps the state is tail-free. -/
theorem tailFree_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (value : α) :
    TailFree (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P) (pure value : StateT _ m α) := by
  intro t o
  simp only [StateT.run_pure, map_pure]

/-- The entry-state form of a tail computation: the lens write-back of `EntryCallbacksAccept.liftOld`. -/
def onTail {α : Type} (work : StateT (Tail n mlSource KemSK P) ProbComp α) : StateT (State n mlSource KemSK P) ProbComp α :=
  mapWork tail (fun t => work.run t) (leave tailLens)

theorem onTail_free {α : Type} (work : StateT (Tail n mlSource KemSK P) ProbComp α) (free : TailFree work) :
    OuterFree (onTail work) := by
  intro e o
  change (fun r => (r.1, leave tailLens (withOuter e o) r.2)) <$> work.run (withOuterT (tail e) (o.1, o.2.1)) =
    (fun r => (r.1, withOuter r.2 o)) <$> ((fun r => (r.1, leave tailLens e r.2)) <$> work.run (tail e))
  rw [free, Functor.map_map, Functor.map_map]
  rfl

/-- A tail-free agreement interpreter: its lifts commute, are input-congruent and keep the placeholder. -/
theorem old_commutes (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp)) (free : ∀ query, TailFree (old query))
    (query : Old.Domain) :
    Commutes (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld (fun query => liftLocal (old query)) query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld old query) := by
  have joint_form := mapWork_joint (n := n) tail (fun t => (old query).run t) (leave tailLens)
  have codex_form := mapWork_codex (n := n) tail (fun t => (old query).run t) (leave tailLens)
  change Commutes (fun before => (fun r => (r.1, leave tailLens before r.2)) <$> coins (n := n) ((old query).run (tail before)))
    (fun before => (fun r => (r.1, leave tailLens before r.2)) <$> OracleComp.liftComp ((old query).run (tail before)) EntrySpec)
  rw [joint_form, codex_form]
  exact local_commutes _ (onTail_free _ (free query))

theorem old_input (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp)) (free : ∀ query, TailFree (old query))
    (query : Old.Domain) :
    Input (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld (n := n) old query) := by
  have codex_form := mapWork_codex (n := n) tail (fun t => (old query).run t) (leave tailLens)
  change Input (fun before => (fun r => (r.1, leave tailLens before r.2)) <$>
    OracleComp.liftComp ((old query).run (tail before)) EntrySpec)
  rw [codex_form]
  exact local_input _ (onTail_free _ (free query))

theorem old_placed (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp)) (free : ∀ query, TailFree (old query))
    (query : Old.Domain) :
    KeepsPlaced (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
      (fun query => liftLocal (n := n) (old query)) query) := by
  have joint_form := mapWork_joint (n := n) tail (fun t => (old query).run t) (leave tailLens)
  change KeepsPlaced (fun before => (fun r => (r.1, leave tailLens before r.2)) <$> coins (n := n) ((old query).run (tail before)))
  rw [joint_form]
  exact local_placed _ (onTail_free _ (free query))

/-! ## Server agreement interpreter -/

section Agreement
variable {ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- Every Server Word primitive leaf (native conversion, generation and DH on the role backend; KEM pool and encapsulation through the early provider or literal encapsulation; the unreachable root leaf) is tail-free. -/
theorem kernelTail_free (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    TailFree (n := n) (mlSource := mlSource) (P := P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail setup checks representation seed selected
        pairs publicKey challenge exposed query) := by
  rcases query with (other | (pool | key)) | root
  · exact tailFree_map (fun t => t.world.auxiliary)
      (fun auxiliary => (RegistrationNativeKemBackend.serverOther setup checks representation seed other).run auxiliary)
      (fun t auxiliary => { t with world := { t.world with auxiliary := auxiliary } }) (fun _ _ => rfl) (fun _ _ _ => rfl)
  · exact tailFree_map (fun t => t.provider)
      (fun provider => (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr (.inl pool))).run provider)
      (fun t provider => { t with provider := provider }) (fun _ _ => rfl) (fun _ _ _ => rfl)
  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail]
    split
    · exact tailFree_map (fun t => t.provider)
        (fun provider => (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
          (.inr (.inr key))).run provider)
        (fun t provider => { t with provider := provider }) (fun _ _ => rfl) (fun _ _ _ => rfl)
    · exact tailFree_lift _
  · exact tailFree_pure _

/-- The concrete Server agreement interpreter is tail-free. -/
theorem agreementTail_free (query : Old.Domain) :
    TailFree (n := n) (mlSource := mlSource) (P := P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementTail setup checks representation seed selected
        pairs publicKey challenge exposed query) := by
  intro t o
  change (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.kernelTail setup checks representation
      seed selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query)).run
        (withOuterT { t with world := { t.world with requests :=
          t.world.requests ++ RegistrationWorldAgreement.recorded query.1 } } o) = _
  exact tailFree_simulate _ (kernelTail_free setup checks representation seed selected pairs publicKey challenge exposed) _ _ o

/-- The Server agreement leaves of the entry and World-external Accept commute. -/
theorem agreement_commutes (query : Old.Domain) :
    Commutes (n := n) (mlSource := mlSource) (P := P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation seed selected
          pairs publicKey challenge exposed) query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementOld setup checks representation seed selected
        pairs publicKey challenge exposed query) :=
  old_commutes _ (agreementTail_free setup checks representation seed selected pairs publicKey challenge exposed) query

theorem agreement_input (query : Old.Domain) :
    Input (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.agreementOld (n := n) (mlSource := mlSource) (P := P)
      setup checks representation seed selected pairs publicKey challenge exposed query) :=
  old_input _ (agreementTail_free setup checks representation seed selected pairs publicKey challenge exposed) query

theorem agreement_placed (query : Old.Domain) :
    KeepsPlaced (n := n) (mlSource := mlSource) (P := P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation seed selected
          pairs publicKey challenge exposed) query) :=
  old_placed _ (agreementTail_free setup checks representation seed selected pairs publicKey challenge exposed) query

end Agreement

/-! ## Retention and the one-use take -/

/-- Replay-aware retention touches only the root-reference frontend. -/
theorem retained_free (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) :
    OuterFree (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained (n := n) (mlSource := mlSource)
      (KemSK := KemSK) (P := P) ready) := by
  intro e o
  change ((match ((match RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready e.front with
      | .fail error => .fail error | .div => .div | .ok (handle, front) => .ok (handle, { withOuter e o with front := front })) :
        RustM (Option Nat × State n mlSource KemSK P)) with
    | .fail error => pure (.fail error, withOuter e o) | .div => pure (.div, withOuter e o)
    | .ok (handle, after) => pure (.ok handle, after)) : ProbComp (RustM (Option Nat) × State n mlSource KemSK P)) =
    (fun r => (r.1, withOuter r.2 o)) <$>
      ((match ((match RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready e.front with
        | .fail error => .fail error | .div => .div | .ok (handle, front) => .ok (handle, { e with front := front })) :
          RustM (Option Nat × State n mlSource KemSK P)) with
      | .fail error => pure (.fail error, e) | .div => pure (.div, e)
      | .ok (handle, after) => pure (.ok handle, after)) : ProbComp (RustM (Option Nat) × State n mlSource KemSK P))
  cases RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready e.front with
  | fail error => exact (map_pure _ _).symm
  | div => exact (map_pure _ _).symm
  | ok result => exact (map_pure _ _).symm

/-- The one-use handle take of Build touches only the frontend and the in-flight keys. -/
theorem take_outer (handle : Nat) (e : State n mlSource KemSK P) (o : Outer n) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle (withOuter e o) =
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle e).1,
        withOuter (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle e).2 o) := rfl

/-! ## Presence leaf -/

section Presence
variable (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)

private theorem lookup_none (entries : Entries) (k : Key) (missing : lookup source hmac entries k = none) :
    k.word = .atom ∧ entries (message k) = none := by
  unfold lookup at missing
  revert missing
  cases kind : k.word with
  | literal value => intro missing; simp at missing
  | atom => intro missing; exact ⟨rfl, missing⟩

private theorem remember_hit (e : State n mlSource KemSK P) (k : Key) (output : Output)
    (found : lookup source hmac e.entries k = some output) : (remember k output e).entries = e.entries := by
  unfold lookup at found
  unfold remember
  revert found
  cases kind : k.word with
  | literal value => intro _; rfl
  | atom => intro found; exact Function.update_eq_self_iff.mpr found.symm

private theorem joint_refused (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (e : State n mlSource KemSK P)
    (refused : ¬RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1)) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive (n := n) source hmac selected).run e =
      pure (false, e) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive
  simp only [StateT.run, refused, ite_false]

private theorem joint_hit (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (e : State n mlSource KemSK P) (output : Output)
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1))
    (found : lookup source hmac e.entries (key selected.1 selected.2) = some output) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive (n := n) source hmac selected).run e =
      pure (true, remember (key selected.1 selected.2) output e) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive
  simp only [StateT.run, admitted, ite_true, found]

private theorem joint_miss (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (e : State n mlSource KemSK P)
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1))
    (missing : lookup source hmac e.entries (key selected.1 selected.2) = none) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive (n := n) source hmac selected).run e =
      (fun output => (true, remember (key selected.1 selected.2) output e)) <$> coins (n := n) ($ᵗ Output) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive
  simp only [StateT.run, admitted, ite_true, missing]

/-- A lazy-table miss draws a fresh uniform entry and caches it. -/
theorem lazy_miss (point : PqxdhCorrelatedExtractFamily.Message) (cache : EntryCache) (missing : cache point = none) :
    (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl (EntrySpec.query (.inr point) : OracleComp EntrySpec Output)).run cache =
      ($ᵗ Output) >>= fun answer => pure (answer, cache.cacheQuery point answer) := by
  rw [simulateQ_spec_query]
  simp [PqxdhRegistrationJointKemSecondEntry.lazyImpl, missing]

/-- The presence leaf commutes: refusals, literals and cached atoms are local on both sides; an atom miss draws one fresh uniform entry on both sides and records it in the entry table and in the lazy cache. -/
theorem receive_commutes (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain) :
    Commutes (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive source hmac selected)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive source hmac selected) := by
  rintro ⟨e, w⟩
  rw [jointRun_run, codexRun_run]
  change _ = Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive source hmac selected).run
      (withWorld e w))).run (OracleSpec.QueryCache.ofFn e.entries))
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1)
  · cases found : lookup source hmac e.entries (key selected.1 selected.2) with
    | some output =>
        rw [joint_hit source hmac selected e output admitted found,
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_hit source hmac selected
            (withWorld e w) output admitted found]
        simp only [simulateQ_pure, StateT.run_pure, map_pure]
        change pure (true, maskJ (withWorld (remember (key selected.1 selected.2) output e) w,
            OracleSpec.QueryCache.ofFn (remember (key selected.1 selected.2) output e).entries)) =
          pure (true, maskJ (withWorld (remember (key selected.1 selected.2) output e) w, OracleSpec.QueryCache.ofFn e.entries))
        rw [remember_hit source hmac e _ output found]
    | none =>
        obtain ⟨kind, empty⟩ := lookup_none source hmac e.entries _ found
        rw [joint_miss source hmac selected e admitted found,
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_miss source hmac selected
            (withWorld e w) admitted found]
        rw [simulateQ_map, StateT.run_map, simulateQ_map, StateT.run_map,
          lazy_miss _ (OracleSpec.QueryCache.ofFn e.entries) empty]
        calc Prod.map id (maskJ ∘ joint) <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$>
              (Prod.map (fun output => (true, remember (key selected.1 selected.2) output e)) id <$>
                (simulateQ PqxdhRecordLiftWorld.effects (coins (n := n) ($ᵗ Output))).run w))
            = (fun r => (true, maskJ (joint (remember (key selected.1 selected.2) r.1 e, r.2)))) <$> (Prod.map id maskW <$>
                (simulateQ PqxdhRecordLiftWorld.effects (coins (n := n) ($ᵗ Output))).run w) := by
              rw [Functor.map_map, Functor.map_map, Functor.map_map]
              congr 1
              funext r
              exact congrArg (Prod.mk true) (maskJ_joint _ r.2).symm
          _ = (fun answer => (true, maskJ (joint (remember (key selected.1 selected.2) answer e, w)))) <$> ($ᵗ Output) := by
              rw [coins_mask, Functor.map_map]
              congr 1
              funext answer
              exact congrArg (Prod.mk true) (maskJ_joint _ w)
          _ = _ := by
              simp only [map_bind, map_pure]
              rw [map_eq_bind_pure_comp]
              congr 1
              funext answer
              simp only [Function.comp_apply, joint, remember, kind]
              rfl
  · rw [joint_refused source hmac selected e admitted,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_refused source hmac selected
        (withWorld e w) admitted]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    rfl

private theorem codex_receive_mask (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (e : State n mlSource KemSK P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive source hmac selected).run (maskE e) =
      (fun r => (r.1, maskE r.2)) <$>
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive source hmac selected).run e := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1)
  · cases found : lookup source hmac e.entries (key selected.1 selected.2) with
    | some output =>
        rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_hit source hmac selected
            (maskE e) output admitted found,
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_hit source hmac selected
            e output admitted found, map_pure]
        rfl
    | none =>
        rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_miss source hmac selected
            (maskE e) admitted found,
          RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_miss source hmac selected
            e admitted found, Functor.map_map]
        rfl
  · rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_refused source hmac selected
        (maskE e) admitted,
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive_refused source hmac selected
        e admitted, map_pure]

/-- A Codex leaf whose run from a masked entry state is the masked run is input-congruent. -/
theorem input_of_mask {α : Type} (work : StateT (State n mlSource KemSK P) (OracleComp EntrySpec) α)
    (masked : ∀ e, work.run (maskE e) = (fun r => (r.1, maskE r.2)) <$> work.run e) : Input work := by
  rintro ⟨e, cache⟩
  rw [codexRun_run, codexRun_run]
  change Prod.map id maskJ <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl (work.run (maskE e))).run cache) = _
  rw [masked, simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map, Functor.map_map]
  congr 1
  funext r
  exact congrArg (Prod.mk r.1.1) (maskJ_idem (r.1.2, r.2))

theorem receive_input (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain) :
    Input (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive (n := n) (mlSource := mlSource)
      (KemSK := KemSK) (P := P) source hmac selected) :=
  input_of_mask _ (codex_receive_mask source hmac selected)

theorem receive_placed (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain) :
    KeepsPlaced (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive source hmac selected) := by
  rintro ⟨e, w⟩ placed r reached
  rw [jointRun_run] at reached
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted (request selected.1)
  · cases found : lookup source hmac e.entries (key selected.1 selected.2) with
    | some output =>
        rw [joint_hit source hmac selected e output admitted found] at reached
        simp only [simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at reached
        subst reached
        exact placed
    | none =>
        rw [joint_miss source hmac selected e admitted found, simulateQ_map, StateT.run_map, Functor.map_map, support_map] at reached
        obtain ⟨inner, _, rfl⟩ := reached
        exact placed
  · rw [joint_refused source hmac selected e admitted] at reached
    simp only [simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at reached
    subst reached
    exact placed

end Presence

/-! ## Steps of the Accept leaves -/

/-- A pure World-free leaf satisfies all three obligations. -/
theorem pure_step {α : Type} (f : State n mlSource KemSK P → α × State n mlSource KemSK P)
    (free : ∀ e o, f (withOuter e o) = ((f e).1, withOuter (f e).2 o)) :
    Step (n := n) (fun before => pure (f before)) (fun before => pure (f before)) :=
  ⟨pure_commutes f free, pure_input f free, pure_placed f free⟩

/-- Retention satisfies all three obligations. -/
theorem retained_step (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) :
    Step (liftLocal (n := n) (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained (mlSource := mlSource)
        (KemSK := KemSK) (P := P) ready))
      (codexLocal (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.retained ready)) :=
  local_step _ (retained_free ready)

/-- The lifts of a tail-free agreement interpreter satisfy all three obligations. -/
theorem old_step (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp)) (free : ∀ query, TailFree (old query))
    (query : Old.Domain) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld (fun query => liftLocal (old query)) query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.liftOld old query) :=
  ⟨old_commutes old free query, old_input old free query, old_placed old free query⟩

/-- The presence leaf satisfies all three obligations. -/
theorem receive_step (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain) :
    Step (n := n) (mlSource := mlSource) (KemSK := KemSK) (P := P)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive source hmac selected)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.receive source hmac selected) :=
  ⟨receive_commutes source hmac selected, receive_input source hmac selected, receive_placed source hmac selected⟩

/-- The driver lift: presence through the entry leaf, every other driver query through stepping interpreters. -/
theorem handler_step (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (otherJ : QueryImpl Old (StateT (State n mlSource KemSK P) (Env n)))
    (otherC : QueryImpl Old (StateT (State n mlSource KemSK P) (OracleComp EntrySpec)))
    (steps : ∀ query, Step (otherJ query) (otherC query))
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler source hmac otherJ query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.handler source hmac otherC query) := by
  cases query with
  | inl selected => exact receive_step source hmac selected
  | inr other => exact steps other

section Side
variable {ι : Type} {base : OracleSpec ι} {Reader Response : Type}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify) (crypto : Pqxdh.Crypto)
    (reserveRegistration : StateT P ProbComp Bool)

/-- The World-free Current side requests: all except Init authentication (A-FA-16c). -/
def SideLocal : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request → Prop
  | .authenticate _ _ => False
  | _ => True

/-- The Current side requests view, tick, pure stored pin and platform reservation satisfy all three obligations. -/
theorem side_step (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request) (isLocal : SideLocal query) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side (n := n) (mlSource := mlSource) (KemSK := KemSK)
        crypto verify reserveRegistration query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.side setup codec route verify reserveRegistration query) := by
  cases query with
  | view =>
      exact pure_step (α := RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.View)
        (fun before => (⟨before.front.control, before.front.consumed⟩, before)) (fun _ _ => rfl)
  | tick =>
      exact pure_step (α := Unit) (fun before => ((), { before with parsedAccepts := before.parsedAccepts + 1 }))
        (fun _ _ => rfl)
  | pin =>
      exact pure_step (α := RustM (core.option.Option session.ServerAuthenticationPin))
        (fun before => (.ok (.Some before.front.pin), before)) (fun _ _ => rfl)
  | authenticate pin packet => exact isLocal.elim
  | reserve =>
      change Step (fun before => (fun r => (r.1, { before with platform := r.2 })) <$>
          coins (n := n) (reserveRegistration.run before.platform))
        (fun before => (fun r => (r.1, { before with platform := r.2 })) <$>
          OracleComp.liftComp (reserveRegistration.run before.platform) EntrySpec)
      rw [mapWork_joint (n := n) (fun before => before.platform) (fun platform => reserveRegistration.run platform)
          (fun before platform => { before with platform := platform }),
        mapWork_codex (n := n) (fun before => before.platform) (fun platform => reserveRegistration.run platform)
          (fun before platform => { before with platform := platform })]
      exact local_step _ (mapWork_free _ _ _ (fun _ _ => rfl) (fun _ _ _ => rfl))

/-- The World-free leaves of the Accept handler: all except Init authentication. -/
def AcceptLocal : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec).Domain → Prop
  | .inr query => SideLocal query
  | .inl _ => True

/-- Every World-free leaf of the Accept handler satisfies all three obligations, for every tail-free agreement interpreter. -/
theorem acceptHandler_step (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (old : QueryImpl Old (StateT (Tail n mlSource KemSK P) ProbComp)) (free : ∀ query, TailFree (old query))
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec).Domain) (isLocal : AcceptLocal query) :
    Step (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler source hmac
        (fun query => liftLocal (old query)) crypto verify reserveRegistration query)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.acceptHandler source hmac old setup codec route verify
        reserveRegistration query) := by
  rcases query with (driver | ready) | side
  · exact handler_step source hmac _ _ (old_step old free) driver
  · exact retained_step ready
  · exact side_step setup codec route verify crypto reserveRegistration side isLocal

end Side

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.pure_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.pure_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.pure_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.pure_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.pure_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.pure_placed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.mapWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.mapWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.mapWork_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.mapWork_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.mapWork_codex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.mapWork_codex

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.mapWork_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.mapWork_joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.TailOuter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.TailOuter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.withOuterT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.withOuterT

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.TailFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.TailFree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tailFree_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tailFree_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tailFree_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tailFree_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tailFree_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tailFree_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tailFree_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.tailFree_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.onTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.onTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.onTail_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.onTail_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.old_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.old_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.old_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.old_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.old_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.old_placed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.kernelTail_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.kernelTail_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.agreementTail_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.agreementTail_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.agreement_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.agreement_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.agreement_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.agreement_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.agreement_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.agreement_placed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.retained_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.retained_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.take_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.take_outer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.lazy_miss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.lazy_miss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.receive_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.receive_commutes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.input_of_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.input_of_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.receive_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.receive_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.receive_placed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.receive_placed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.pure_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.pure_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.retained_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.retained_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.old_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.old_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.receive_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.receive_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.handler_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.handler_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.SideLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.SideLocal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.side_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.side_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.AcceptLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.AcceptLocal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.acceptHandler_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.acceptHandler_step
