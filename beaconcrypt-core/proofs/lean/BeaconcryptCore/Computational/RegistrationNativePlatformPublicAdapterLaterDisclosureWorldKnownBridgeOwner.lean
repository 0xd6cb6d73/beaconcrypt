-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeOwnerFront
/-! The owner part of the Bridge run invariant (A-FA-17 step V3, item R4 = fact F2 on actual runs).

Native step summaries (any World): every native query decreases no owner rank (`native_owner_up`), so the terminal phases `aborted`/`established` are never left; a query other than Finish adds no owner install (`native_owner_other`, `LogOwnerSame`); a Finish of owner `o` either keeps the log and replies `none`, or needs `o` in phase `initSent` before the query, leaves `o` terminal and adds exactly the ready-query install of `o` (`native_owner_finish`).

`OwnerBridge transcript entry log` relates the native transcript, the entry state and the install log:
- every logged `.owner o` install has `beacons[o]` terminal (`installed`);
- at most one `.owner o` install per `o` (`unique`);
- every logged `.owner o` install has the ready-query shape `⟨.owner o, ready.reference, slotOf true mid ready.reference⟩` (`logged`);
- every successful Finish entry `finish o raw ↦ some _` has an `.owner o` install (`finished`), and there is at most one such entry per `o` (`single`).
It holds at the start and is preserved by every native query (`owner_core`, `owner_quiet`) and secrecy entry (`owner_secret`); on every World-run outcome of `ghostWork` the final transcript, entry state and log satisfy it (`ghost_owner_bridge`). Consequence (`ownerBridge_find`): for a successful Finish entry of `o`, the most-recent lookup `log.find? (·.handle = .owner o)` returns the unique `.owner o` install, and that entry is the only successful Finish of `o`. Since the install is added only by a Finish step of `o` whose owner was `initSent` (and every later Finish of `o` finds `o` terminal), it is the install written at the ready query of that unique Finish. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA slotOf)
open RegistrationNativeEntropyRun (Outcome)

/-! ## Log relations -/

section Logs
variable {n : Nat}

/-- The log is unchanged or gains one install that is not an owner install. -/
def LogOwnerSame (log log' : Log n) : Prop :=
  log' = log ∨ ∃ install : Install n, log' = install :: log ∧ ∀ owner, install.handle ≠ .owner owner

theorem logOwnerSame_mem (log log' : Log n) (same : LogOwnerSame log log') (install : Install n) (mem : install ∈ log')
    (owner : Nat) (handle : install.handle = .owner owner) : install ∈ log := by
  rcases same with rfl | ⟨added, rfl, notOwner⟩
  · exact mem
  · rcases List.mem_cons.mp mem with rfl | old
    · exact absurd handle (notOwner owner)
    · exact old

theorem logOwnerSame_count (log log' : Log n) (same : LogOwnerSame log log') (owner : Nat) :
    log'.countP (fun install => decide (install.handle = .owner owner)) =
      log.countP (fun install => decide (install.handle = .owner owner)) := by
  rcases same with rfl | ⟨added, rfl, notOwner⟩
  · rfl
  · rw [List.countP_cons_of_neg]
    simpa using notOwner owner

theorem logOwnerSame_sub (log log' : Log n) (same : LogOwnerSame log log') : ∀ install ∈ log, install ∈ log' := by
  intro install mem
  rcases same with rfl | ⟨added, rfl, -⟩
  · exact mem
  · exact List.mem_cons_of_mem _ mem

/-- Two members satisfying a predicate counted at most once are equal. -/
theorem countP_le_one_eq {α : Type} (p : α → Bool) (l : List α) (bounded : l.countP p ≤ 1) (a b : α) (ma : a ∈ l)
    (mb : b ∈ l) (pa : p a = true) (pb : p b = true) : a = b := by
  induction l with
  | nil => cases ma
  | cons head tail ih =>
    by_cases ph : p head = true
    · rw [List.countP_cons_of_pos ph] at bounded
      have none : ∀ x ∈ tail, p x = false := by
        intro x mx
        by_contra px
        have positive : 0 < tail.countP p := List.countP_pos_iff.mpr ⟨x, mx, by simpa using px⟩
        omega
      rcases List.mem_cons.mp ma with rfl | ta <;> rcases List.mem_cons.mp mb with rfl | tb
      · rfl
      · rw [none b tb] at pb; cases pb
      · rw [none a ta] at pa; cases pa
      · rw [none a ta] at pa; cases pa
    · have ph' : p head = false := by simpa using ph
      rw [List.countP_cons_of_neg (by simp [ph'])] at bounded
      rcases List.mem_cons.mp ma with rfl | ta
      · rw [ph'] at pa; cases pa
      · rcases List.mem_cons.mp mb with rfl | tb
        · rw [ph'] at pb; cases pb
        · exact ih bounded ta tb

end Logs

theorem resultOption_none {α : Type} (reply : RustM (Option α)) (nonsome : ∀ value, reply ≠ .ok (some value)) :
    RegistrationNativeRawAdapter.resultOption reply = none := by
  cases reply with
  | ok value =>
    cases value with
    | none => rfl
    | some value => exact absurd rfl (nonsome value)
  | fail error => rfl
  | div => rfl

/-! ## Finish entries -/

/-- A successful native Finish entry of `owner` with response `raw` at transcript position `index`. -/
def FinishEntry (transcript : List RegistrationNativeInterface.Entry) (index owner : Nat) (raw : Pqxdh.Bytes) : Prop :=
  ∃ bytes, transcript[index]? = some (⟨.inl (.inr (.finish owner raw)), some bytes⟩ : RegistrationNativeInterface.Entry)

theorem finishEntry_lt (transcript : List RegistrationNativeInterface.Entry) (index owner : Nat) (raw : Pqxdh.Bytes)
    (entry : FinishEntry transcript index owner raw) : index < transcript.length := by
  obtain ⟨bytes, found⟩ := entry
  exact (List.getElem?_eq_some_iff.mp found).1

theorem finishEntry_append (transcript : List RegistrationNativeInterface.Entry) (entry : RegistrationNativeInterface.Entry)
    (index owner : Nat) (raw : Pqxdh.Bytes) (found : FinishEntry (transcript ++ [entry]) index owner raw) :
    FinishEntry transcript index owner raw ∨
      (index = transcript.length ∧ ∃ bytes, entry = ⟨.inl (.inr (.finish owner raw)), some bytes⟩) := by
  obtain ⟨bytes, found⟩ := found
  rcases Nat.lt_or_ge index transcript.length with below | above
  · rw [List.getElem?_append_left below] at found
    exact .inl ⟨bytes, found⟩
  · rw [List.getElem?_append_right above] at found
    rcases Nat.eq_or_lt_of_le above with same | beyond
    · subst same
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at found
      exact .inr ⟨rfl, bytes, found⟩
    · have absent : [entry][index - transcript.length]? = none :=
        List.getElem?_eq_none (by simp only [List.length_singleton]; omega)
      rw [absent] at found
      cases found

theorem finishEntry_old (transcript : List RegistrationNativeInterface.Entry) (entry : RegistrationNativeInterface.Entry)
    (index owner : Nat) (raw : Pqxdh.Bytes) (old : FinishEntry transcript index owner raw) :
    FinishEntry (transcript ++ [entry]) index owner raw := by
  obtain ⟨bytes, found⟩ := old
  exact ⟨bytes, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]; exact found⟩

theorem entry_finish_query (query : RegistrationNativeInterface.Spec.Domain)
    (reply : RegistrationNativeInterface.FullSpec.Range (.inl query)) (owner : Nat) (raw : Pqxdh.Bytes) (bytes : Pqxdh.Bytes)
    (same : (⟨.inl query, reply⟩ : RegistrationNativeInterface.Entry) = ⟨.inl (.inr (.finish owner raw)), some bytes⟩) :
    query = .inr (.finish owner raw) := by
  cases same
  rfl

/-! ## The invariant -/

section Inv
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- Owner part of the Bridge (clause 5 and fact F2 on actual runs). -/
structure OwnerBridge (transcript : List RegistrationNativeInterface.Entry) (e : State n mlSource KemSK P) (log : Log n) :
    Prop where
  installed : ∀ install ∈ log, ∀ owner, install.handle = .owner owner → OwnerFinal e.beacons owner
  unique : ∀ owner, log.countP (fun install => decide (install.handle = .owner owner)) ≤ 1
  logged : ∀ install ∈ log, ∀ owner, install.handle = .owner owner →
    ∃ (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (mid : State n mlSource KemSK P),
      install = ⟨.owner owner, ready.reference, slotOf true mid ready.reference⟩
  finished : ∀ index owner raw, FinishEntry transcript index owner raw → ∃ install ∈ log, install.handle = .owner owner
  single : ∀ index index' owner raw raw', FinishEntry transcript index owner raw → FinishEntry transcript index' owner raw' →
    index = index'

theorem owner_start (e : State n mlSource KemSK P) : OwnerBridge [] e ([] : Log n) := by
  refine ⟨fun install mem => absurd mem List.not_mem_nil, fun owner => (by simp), fun install mem => absurd mem List.not_mem_nil,
    ?_, ?_⟩
  · intro index owner raw entry
    exact absurd (finishEntry_lt _ _ _ _ entry) (Nat.not_lt_zero _)
  · intro index index' owner raw raw' entry
    exact absurd (finishEntry_lt _ _ _ _ entry) (Nat.not_lt_zero _)

/-- The unique owner install and the unique successful Finish entry of an owner. -/
theorem ownerBridge_find (transcript : List RegistrationNativeInterface.Entry) (e : State n mlSource KemSK P) (log : Log n)
    (held : OwnerBridge transcript e log) (index owner : Nat) (raw : Pqxdh.Bytes)
    (entry : FinishEntry transcript index owner raw) :
    ∃ install, log.find? (fun install => decide (install.handle = .owner owner)) = some install ∧ install ∈ log ∧
      install.handle = .owner owner ∧ (∀ other ∈ log, other.handle = .owner owner → other = install) ∧
      OwnerFinal e.beacons owner ∧
      (∃ (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (mid : State n mlSource KemSK P),
        install = ⟨.owner owner, ready.reference, slotOf true mid ready.reference⟩) ∧
      ∀ index' raw', FinishEntry transcript index' owner raw' → index' = index := by
  obtain ⟨present, mem, handle⟩ := held.finished index owner raw entry
  cases found : log.find? (fun install => decide (install.handle = .owner owner)) with
  | none =>
      rw [List.find?_eq_none] at found
      exact absurd (decide_eq_true handle) (found present mem)
  | some install =>
      have mem' := List.mem_of_find?_eq_some found
      have handle' : install.handle = .owner owner := by
        simpa using List.find?_some found
      refine ⟨install, rfl, mem', handle', fun other mem'' handle'' => ?_, held.installed install mem' owner handle',
        held.logged install mem' owner handle', fun index' raw' entry' => held.single index' index owner raw' raw entry' entry⟩
      exact countP_le_one_eq _ log (held.unique owner) other install mem'' mem' (by simpa using handle'')
        (by simpa using handle')

/-- Appending an entry that is not a successful Finish, with ranks not decreasing and no new owner install, keeps the invariant. -/
theorem owner_frame (transcript : List RegistrationNativeInterface.Entry) (entry : RegistrationNativeInterface.Entry)
    (e e' : State n mlSource KemSK P) (log log' : Log n) (held : OwnerBridge transcript e log)
    (notFinish : ∀ owner raw bytes, entry ≠ ⟨.inl (.inr (.finish owner raw)), some bytes⟩)
    (up : RankUp e.beacons e'.beacons) (same : LogOwnerSame log log') :
    OwnerBridge (transcript ++ [entry]) e' log' := by
  have old : ∀ index owner raw, FinishEntry (transcript ++ [entry]) index owner raw → FinishEntry transcript index owner raw := by
    intro index owner raw found
    rcases finishEntry_append transcript entry index owner raw found with old | ⟨-, bytes, same⟩
    · exact old
    · exact absurd same (notFinish owner raw bytes)
  refine ⟨fun install mem owner handle => ?_, fun owner => ?_, fun install mem owner handle => ?_,
    fun index owner raw found => ?_, fun index index' owner raw raw' found found' => ?_⟩
  · exact ownerFinal_up _ _ owner up (held.installed install (logOwnerSame_mem log log' same install mem owner handle) owner handle)
  · rw [logOwnerSame_count log log' same owner]
    exact held.unique owner
  · exact held.logged install (logOwnerSame_mem log log' same install mem owner handle) owner handle
  · obtain ⟨install, mem, handle⟩ := held.finished index owner raw (old index owner raw found)
    exact ⟨install, logOwnerSame_sub log log' same install mem, handle⟩
  · exact held.single index index' owner raw raw' (old index owner raw found) (old index' owner raw' found')

/-- A Finish step that needs `initSent` before it, leaves the owner terminal and adds its ready-query install keeps the invariant. -/
theorem owner_install (transcript : List RegistrationNativeInterface.Entry) (entry : RegistrationNativeInterface.Entry)
    (e e' : State n mlSource KemSK P) (log : Log n) (held : OwnerBridge transcript e log) (owner : Nat)
    (onlyOwner : ∀ owner' raw bytes, entry = ⟨.inl (.inr (.finish owner' raw)), some bytes⟩ → owner' = owner)
    (up : RankUp e.beacons e'.beacons) (started : OwnerStarted e.beacons owner) (final : OwnerFinal e'.beacons owner)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (mid : State n mlSource KemSK P) :
    OwnerBridge (transcript ++ [entry]) e' (⟨.owner owner, ready.reference, slotOf true mid ready.reference⟩ :: log) := by
  have noInstall : ∀ install ∈ log, install.handle ≠ .owner owner :=
    fun install mem handle => ownerStarted_final _ _ started (held.installed install mem owner handle)
  have noEntry : ∀ index raw, ¬ FinishEntry transcript index owner raw := by
    intro index raw found
    obtain ⟨install, mem, handle⟩ := held.finished index owner raw found
    exact noInstall install mem handle
  have cases_entry : ∀ index owner' raw, FinishEntry (transcript ++ [entry]) index owner' raw →
      FinishEntry transcript index owner' raw ∨ (index = transcript.length ∧ owner' = owner) := by
    intro index owner' raw found
    rcases finishEntry_append transcript entry index owner' raw found with old | ⟨same, bytes, shape⟩
    · exact .inl old
    · exact .inr ⟨same, onlyOwner owner' raw bytes shape⟩
  refine ⟨fun install mem owner' handle => ?_, fun owner' => ?_, fun install mem owner' handle => ?_,
    fun index owner' raw found => ?_, fun index index' owner' raw raw' found found' => ?_⟩
  · rcases List.mem_cons.mp mem with rfl | old
    · cases handle
      exact final
    · exact ownerFinal_up _ _ owner' up (held.installed install old owner' handle)
  · rw [List.countP_cons]
    by_cases same : owner' = owner
    · subst same
      have zero : log.countP (fun install => decide (install.handle = .owner owner')) = 0 :=
        List.countP_eq_zero.mpr (fun install mem => by simpa using noInstall install mem)
      rw [zero]
      simp
    · have miss : decide ((⟨.owner owner, ready.reference, slotOf true mid ready.reference⟩ : Install n).handle =
          .owner owner') = false := by
        simp only [decide_eq_false_iff_not]
        intro handle
        cases handle
        exact same rfl
      rw [miss]
      simpa using held.unique owner'
  · rcases List.mem_cons.mp mem with rfl | old
    · cases handle
      exact ⟨ready, mid, rfl⟩
    · exact held.logged install old owner' handle
  · rcases cases_entry index owner' raw found with old | ⟨-, rfl⟩
    · obtain ⟨install, mem, handle⟩ := held.finished index owner' raw old
      exact ⟨install, List.mem_cons_of_mem _ mem, handle⟩
    · exact ⟨_, List.mem_cons_self, rfl⟩
  · rcases cases_entry index owner' raw found with old | ⟨same, rfl⟩ <;>
      rcases cases_entry index' owner' raw' found' with old' | ⟨same', owned⟩
    · exact held.single index index' owner' raw raw' old old'
    · subst owned
      exact absurd old (noEntry index raw)
    · exact absurd old' (noEntry index' raw')
    · rw [same, same']

theorem owner_secret (transcript : List RegistrationNativeInterface.Entry) (e : State n mlSource KemSK P) (log : Log n)
    (secrecy : PqxdhDeploymentInterface.Secrecy) (reply : RegistrationNativeInterface.FullSpec.Range (.inr secrecy))
    (held : OwnerBridge transcript e log) :
    OwnerBridge (transcript ++ [⟨.inr secrecy, reply⟩]) e log :=
  owner_frame transcript _ e e log log held (fun owner raw bytes same => by cases same) (rankUp_refl _) (.inl rfl)

end Inv

/-! ## Template, step and native summaries -/

section Template
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- Every World family callback other than Accept, Build and Finish decreases no owner rank. -/
theorem family_owner_up (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (hide : State n mlSource KemSK P → Key → Option (PqxdhRecordLiftInterface.Slot n))
    (exposed : Bool) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (notAccept : ∀ raw, query ≠ .inl (.inr (.accept raw)))
    (notBuild : ∀ session payload, query ≠ .inl (.inr (.build session payload)))
    (notFinish : ∀ owner raw, query ≠ .inl (.inr (.finish owner raw))) (e : State n mlSource KemSK P) :
    ∀ r ∈ support ((family setup checks representation created selected pairs publicKey challenge writer credential view
      failure allocation reserveRegistration reservePeer erased helper hide exposed query).run e), RankUp e.beacons r.2.beacons := by
  rcases query with (coin | command) | refused
  · exact quiet_up setup checks representation created selected pairs publicKey challenge writer _ (by trivial) e
  · cases command
    case accept raw => exact absurd rfl (notAccept raw)
    case build session payload => exact absurd rfl (notBuild session payload)
    case finish owner raw => exact absurd rfl (notFinish owner raw)
    all_goals exact quiet_up setup checks representation created selected pairs publicKey challenge writer _ (by trivial) e
  · cases refused
    all_goals exact quiet_up setup checks representation created selected pairs publicKey challenge writer _ (by trivial) e

/-- Every decorated template query other than Accept, Build and Finish decreases no owner rank and keeps the log. -/
theorem template_owner_other (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (selectedAccept ordinal : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (notAccept : ∀ raw, query ≠ .inl (.inr (.accept raw)))
    (notBuild : ∀ session payload, query ≠ .inl (.inr (.build session payload)))
    (notFinish : ∀ owner raw, query ≠ .inl (.inr (.finish owner raw))) (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostTemplate setup checks representation created selected pairs publicKey challenge writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept (.inl (ordinal, query))).run s),
      RankUp s.1.beacons y.2.1.beacons ∧ y.2.2 = s.2 := by
  intro y hy
  have generic : y ∈ support ((tap (templateService setup checks representation created selected pairs publicKey challenge
      writer credential view failure allocation reserveRegistration reservePeer erased helper (slotOf false) selectedAccept
      (.inl (ordinal, query))) (fun _ _ log => log)).run s) := by
    rcases query with (coin | command) | refused
    · exact hy
    · cases command
      case build session payload => exact absurd rfl (notBuild session payload)
      case finish owner raw => exact absurd rfl (notFinish owner raw)
      all_goals exact hy
    · cases refused <;> exact hy
  obtain ⟨r, hr, rfl⟩ := tap_support _ _ s y generic
  exact ⟨family_owner_up setup checks representation writer credential view failure allocation reserveRegistration
    reservePeer erased helper created selected pairs publicKey challenge (slotOf false) _ query notAccept notBuild notFinish
    s.1 r hr, rfl⟩

/-- The decorated template Build keeps the owner list. -/
theorem template_build_beacons (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (selectedAccept ordinal session : Nat) (payload : Option (Slice U8))
    (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostTemplate setup checks representation created selected pairs publicKey challenge writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept
      (.inl (ordinal, .inl (.inr (.build session payload))))).run s), y.2.1.beacons = s.1.beacons := by
  intro y hy
  simp only [ghostTemplate, tap, StateT.run, support_map] at hy
  obtain ⟨r, mem, rfl⟩ := hy
  change r ∈ support (((fun result => RegistrationNativeRawAdapter.responseOption
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result)) <$>
    build (slotOf false) setup credential view failure allocation erased reservePeer helper writer setup.hmac session
      (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))).run s.1) at mem
  rw [StateT.run_map, support_map] at mem
  obtain ⟨q, built, rfl⟩ := mem
  have framed := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_frame
    (fun request => StateT.lift (adHashEnv request)) pin (reserve reservePeer) present
    (service (slotOf false) setup.source view failure allocation erased helper (RegistrationNativeMldsa.owned mlSource credential)
      writer setup.hmac s.1) session (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)) s.1.front
  rw [world_build_run] at built
  unfold frontend at built
  rw [← framed, StateT.run_map, Functor.map_map, support_map] at built
  obtain ⟨inner, -, rfl⟩ := built
  rfl

/-- The decorated template Finish: ranks do not decrease, and either the log is kept and the reply is `none`, or the owner was `initSent` before, is terminal after, and the log gained exactly its ready-query install. -/
theorem template_owner_finish (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (selectedAccept ordinal owner : Nat) (raw : Slice U8)
    (s : State n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostTemplate setup checks representation created selected pairs publicKey challenge writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept
      (.inl (ordinal, .inl (.inr (.finish owner raw))))).run s),
      RankUp s.1.beacons y.2.1.beacons ∧
        ((y.2.2 = s.2 ∧ y.1 = none) ∨
          (OwnerStarted s.1.beacons owner ∧ OwnerFinal y.2.1.beacons owner ∧
            ∃ (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (mid : State n mlSource KemSK P),
              y.2.2 = ⟨.owner owner, ready.reference, slotOf true mid ready.reference⟩ :: s.2)) := by
  intro y hy
  change y ∈ support ((RegistrationNativeRawAdapter.resultOption <$> ghostFinish setup.hmac
    (agreementBeacon setup selected pairs publicKey challenge
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
        (.inl (ordinal, .inl (.inr (.finish owner raw))))))
    setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
    (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))).run s) at hy
  rw [StateT.run_map, support_map] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨up, outcome⟩ := ghost_finish_owner setup selected pairs publicKey challenge _ _ owner _ s z hz
  refine ⟨up, ?_⟩
  rcases outcome with ⟨log, nonsome⟩ | later
  · exact .inl ⟨log, resultOption_none z.1 nonsome⟩
  · exact .inr later

/-- Every decorated environment step other than Accept, Build and Finish decreases no owner rank and keeps the log. -/
theorem step_owner_other (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (command : RegistrationNativeEntropyInterface.EnvQuery) (notAccept : ∀ raw, command.val ≠ .accept raw)
    (notBuild : ∀ session payload, command.val ≠ .build session payload)
    (notFinish : ∀ owner raw, command.val ≠ .finish owner raw) (s : EA n mlSource KemSK P × Log n) (y)
    (hy : y ∈ support ((ghostStep setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared command).run s)) :
    RankUp s.1.entry.beacons y.2.1.entry.beacons ∧ y.2.2 = s.2 := by
  have annotated : ∀ (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain),
      (∀ raw, low ≠ .inl (.inr (.accept raw))) → (∀ session payload, low ≠ .inl (.inr (.build session payload))) →
      (∀ owner raw, low ≠ .inl (.inr (.finish owner raw))) →
      ∀ z ∈ support ((ghostAnnotated setup checks representation writer credential view failure allocation
        reserveRegistration reservePeer erased helper selectedAccept selected prepared low).run s),
        RankUp s.1.entry.beacons z.2.1.entry.beacons ∧ z.2.2 = s.2 := by
    intro low na nb nf z hz
    obtain ⟨r, hr, -, entry, log, -, -⟩ := annotated_support setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared low s z hz
    rw [entry, log]
    exact template_owner_other setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper _ _ _ _ _ _ _ low na nb nf _ r hr
  rcases command with ⟨command, environment⟩
  change y ∈ support ((simulateQ (ghostAnnotated setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command))).run s) at hy
  cases command with
  | accept raw => exact absurd rfl (notAccept raw)
  | build session payload => exact absurd rfl (notBuild session payload)
  | finish owner raw => exact absurd rfl (notFinish owner raw)
  | _ =>
      simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at hy
      repeat' split at hy
      all_goals first
        | (simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
           subst hy
           exact ⟨rankUp_refl _, rfl⟩)
        | (simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at hy
           exact annotated _ (fun _ same => by simp at same) (fun _ _ same => by simp at same)
             (fun _ _ same => by simp at same) _ hy)

/-- A decorated environment Finish step (see `template_owner_finish`). -/
theorem step_owner_finish (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (owner : Nat) (raw : Pqxdh.Bytes) (s : EA n mlSource KemSK P × Log n) (y)
    (hy : y ∈ support ((ghostStep setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared ⟨.finish owner raw, trivial⟩).run s)) :
    RankUp s.1.entry.beacons y.2.1.entry.beacons ∧
      ((y.2.2 = s.2 ∧ y.1 = none) ∨
        (OwnerStarted s.1.entry.beacons owner ∧ OwnerFinal y.2.1.entry.beacons owner ∧
          ∃ (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (mid : State n mlSource KemSK P),
            y.2.2 = ⟨.owner owner, ready.reference, slotOf true mid ready.reference⟩ :: s.2)) := by
  change y ∈ support ((simulateQ (ghostAnnotated setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.finish owner raw)))).run s) at hy
  have annotated : ∀ (raw' : Slice U8) z, z ∈ support ((ghostAnnotated setup checks representation writer credential view
      failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared
      (.inl (.inr (.finish owner raw')))).run s) →
      RankUp s.1.entry.beacons z.2.1.entry.beacons ∧
        ((z.2.2 = s.2 ∧ z.1 = none) ∨
          (OwnerStarted s.1.entry.beacons owner ∧ OwnerFinal z.2.1.entry.beacons owner ∧
            ∃ (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (mid : State n mlSource KemSK P),
              z.2.2 = ⟨.owner owner, ready.reference, slotOf true mid ready.reference⟩ :: s.2)) := by
    intro raw' z hz
    obtain ⟨r, hr, reply, entry, log, -, -⟩ := annotated_support setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared _ s z hz
    obtain ⟨up, outcome⟩ := template_owner_finish setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper _ _ _ _ _ _ _ owner _ _ r hr
    rw [entry, log, reply]
    exact ⟨up, outcome⟩
  simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at hy
  split at hy
  · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at hy
    exact annotated _ y hy
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
    subst hy
    exact ⟨rankUp_refl _, .inl ⟨rfl, rfl⟩⟩

/-- Native-level summary of a decorated Finish query (any World, any reserve). -/
theorem native_owner_finish {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserve : Nat → StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp)) (owner : Nat) (raw : Pqxdh.Bytes)
    (x : (EA n mlSource KemSK P × Log n) × W) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) reserve world
      (.inr (.finish owner raw))).run x)) :
    RankUp x.1.1.entry.beacons y.2.1.1.entry.beacons ∧
      ((y.2.1.2 = x.1.2 ∧ y.1 = none) ∨
        (OwnerStarted x.1.1.entry.beacons owner ∧ OwnerFinal y.2.1.1.entry.beacons owner ∧
          ∃ (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (mid : State n mlSource KemSK P),
            y.2.1.2 = ⟨.owner owner, ready.reference, slotOf true mid ready.reference⟩ :: x.1.2)) := by
  have bare := native_bare _ _ world _ x y hy
  simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
    RegistrationNativePlatformGatedNativeEntropy.post, bind_pure, RegistrationNativeEntropyWorld.environmentStep,
    StateT.run] at bare
  exact step_owner_finish setup checks representation writer credential view failure allocation reserveRegistration
    reservePeer erased helper selectedAccept selected prepared owner raw x.1 _ (support_simulate_subset _ _ bare)

/-- Native-level owner-list frame of a decorated Build query (any World, any reserve). -/
theorem native_build_beacons {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserve : Nat → StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp)) (session : Nat)
    (payload : Option Pqxdh.Bytes) (x : (EA n mlSource KemSK P × Log n) × W) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) reserve world
      (.inr (.build session payload))).run x)) :
    y.2.1.1.entry.beacons = x.1.1.entry.beacons := by
  have bare := native_bare _ _ world _ x y hy
  simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
    RegistrationNativePlatformGatedNativeEntropy.post, bind_pure, RegistrationNativeEntropyWorld.environmentStep,
    StateT.run] at bare
  have stepped := support_simulate_subset _ _ bare
  have annotated : ∀ (payload : Option (Slice U8)) z, z ∈ support ((ghostAnnotated setup checks representation writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared
      (.inl (.inr (.build session payload)))).run x.1) → z.2.1.entry.beacons = x.1.1.entry.beacons := by
    intro payload z hz
    obtain ⟨r, hr, -, entry, -, -, -⟩ := annotated_support setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared _ x.1 z hz
    rw [entry]
    exact template_build_beacons setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper _ _ _ _ _ _ _ session payload _ r hr
  change (y.1, y.2.1) ∈ support ((simulateQ (ghostAnnotated setup checks representation writer credential view failure
    allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr (.build session payload)))).run x.1) at stepped
  cases payload with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at stepped
    exact annotated none _ stepped
  | some bytes =>
    simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower] at stepped
    split at stepped
    · simp only [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query] at stepped
      exact annotated _ _ stepped
    · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at stepped
      have same : y.2.1 = x.1 := congrArg Prod.snd stepped
      rw [same]

/-- Native-level summary of every decorated query other than Finish (any World): no owner rank decreases and no owner install is added. -/
theorem native_owner_other {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp))
    (query : RegistrationNativeInterface.Spec.Domain) (notFinish : ∀ owner raw, query ≠ .inr (.finish owner raw))
    (x : (EA n mlSource KemSK P × Log n) × W) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame) world
      query).run x)) :
    RankUp x.1.1.entry.beacons y.2.1.1.entry.beacons ∧ LogOwnerSame x.1.2 y.2.1.2 := by
  have bare := native_bare _ _ world _ x y hy
  by_cases quiet : NonEnv query
  · obtain ⟨platform, same⟩ := native_quiet_state _ reserveFrame query quiet x.1 _ bare
    rw [show y.2.1 = _ from same]
    exact ⟨rankUp_refl _, .inl rfl⟩
  · rcases query with coin | command
    · exact absurd trivial quiet
    · cases command
      case accept raw =>
        obtain ⟨log, outcome⟩ := native_accept setup checks representation writer credential view failure allocation
          reserveRegistration reservePeer erased helper selectedAccept selected prepared _ world raw x y hy
        refine ⟨?_, .inl log⟩
        rcases outcome with ⟨-, -, entry⟩ | ⟨packet, -, mapped⟩
        · rw [entry]
          exact rankUp_refl _
        · rw [mapped.beacons]
          exact rankUp_refl _
      case build session payload =>
        obtain ⟨logged, -⟩ := native_build_log setup checks representation writer credential view failure allocation
          reserveRegistration reservePeer erased helper selectedAccept selected prepared _ world session payload x y hy
        refine ⟨?_, ?_⟩
        · rw [native_build_beacons setup checks representation writer credential view failure allocation
            reserveRegistration reservePeer erased helper selectedAccept selected prepared _ world session payload x y hy]
          exact rankUp_refl _
        · rw [logged]
          unfold buildNote
          split
          · exact .inr ⟨_, rfl, fun owner same => by cases same⟩
          · exact .inl rfl
      case finish owner raw => exact absurd rfl (notFinish owner raw)
      all_goals first
        | exact absurd trivial quiet
        | (simp only [RegistrationNativePlatformGatedNativeEntropy.native, RegistrationNativeEntropyWorld.native,
            RegistrationNativePlatformGatedNativeEntropy.post, bind_pure, RegistrationNativeEntropyWorld.environmentStep,
            StateT.run] at bare
           obtain ⟨up, log⟩ := step_owner_other setup checks representation writer credential view failure allocation
             reserveRegistration reservePeer erased helper selectedAccept selected prepared _ (fun _ same => by simp at same)
             (fun _ _ same => by simp at same) (fun _ _ same => by simp at same) x.1 _ (support_simulate_subset _ _ bare)
           exact ⟨up, .inl log⟩)

/-- F2 at the native level: no native query decreases an owner rank; in particular `aborted`/`established` are never left. -/
theorem native_owner_up {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp))
    (query : RegistrationNativeInterface.Spec.Domain) (x : (EA n mlSource KemSK P × Log n) × W) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame) world
      query).run x)) :
    RankUp x.1.1.entry.beacons y.2.1.1.entry.beacons := by
  by_cases isFinish : ∃ owner raw, query = .inr (.finish owner raw)
  · obtain ⟨owner, raw, rfl⟩ := isFinish
    exact (native_owner_finish setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared _ world owner raw x y hy).1
  · exact (native_owner_other setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared reserveFrame world query
      (fun owner raw same => isFinish ⟨owner, raw, same⟩) x y hy).1

/-- Every recorded native query preserves the owner invariant (any World). -/
theorem owner_core {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp))
    (query : RegistrationNativeInterface.Spec.Domain) (transcript : List RegistrationNativeInterface.Entry)
    (e : EA n mlSource KemSK P × Log n) (w : W) (held : OwnerBridge transcript e.1.entry e.2) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame) world
      query).run (e, w))) :
    OwnerBridge (transcript ++ [⟨.inl query, y.1⟩]) y.2.1.1.entry y.2.1.2 := by
  by_cases isFinish : ∃ owner raw, query = .inr (.finish owner raw)
  · obtain ⟨owner, raw, rfl⟩ := isFinish
    obtain ⟨up, outcome⟩ := native_owner_finish setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared _ world owner raw (e, w) y hy
    rcases outcome with ⟨log, silent⟩ | ⟨started, final, ready, mid, log⟩
    · refine owner_frame transcript _ _ _ e.2 y.2.1.2 held (fun owner' raw' bytes same => ?_) up (.inl log)
      revert same
      rw [silent]
      intro same
      cases same
    · rw [log]
      exact owner_install transcript _ _ _ e.2 held owner (fun owner' raw' bytes same => by
        have shape := entry_finish_query _ _ owner' raw' bytes same
        simp only [Sum.inr.injEq, RegistrationNativeInterface.Command.finish.injEq] at shape
        exact shape.1.symm) up started final
        ready mid
  · have notFinish : ∀ owner raw, query ≠ .inr (.finish owner raw) := fun owner raw same => isFinish ⟨owner, raw, same⟩
    obtain ⟨up, same⟩ := native_owner_other setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared reserveFrame world query notFinish
      (e, w) y hy
    exact owner_frame transcript _ _ _ e.2 y.2.1.2 held
      (fun owner raw bytes shape => notFinish owner raw (entry_finish_query query y.1 owner raw bytes shape)) up same

/-- A coin or send query of the secrecy callbacks (no transcript entry) preserves the owner invariant. -/
theorem owner_quiet {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp))
    (query : RegistrationNativeInterface.Spec.Domain)
    (quiet : PqxdhDeploymentSecrecy.coinOrSend (RegistrationNativeInterface.eraseCore query) = true)
    (transcript : List RegistrationNativeInterface.Entry) (e : EA n mlSource KemSK P × Log n) (w : W)
    (held : OwnerBridge transcript e.1.entry e.2) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame) world
      query).run (e, w))) :
    OwnerBridge transcript y.2.1.1.entry y.2.1.2 := by
  have notFinish : ∀ owner raw, query ≠ .inr (.finish owner raw) := by
    intro owner raw same
    subst same
    simp [RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
      PqxdhDeploymentSecrecy.coinOrSend] at quiet
  obtain ⟨up, same⟩ := native_owner_other setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared reserveFrame world query notFinish (e, w) y hy
  refine ⟨fun install mem owner handle => ?_, fun owner => ?_, fun install mem owner handle => ?_,
    fun index owner raw found => ?_, held.single⟩
  · exact ownerFinal_up _ _ owner up
      (held.installed install (logOwnerSame_mem _ _ same install mem owner handle) owner handle)
  · rw [logOwnerSame_count _ _ same owner]
    exact held.unique owner
  · exact held.logged install (logOwnerSame_mem _ _ same install mem owner handle) owner handle
  · obtain ⟨install, mem, handle⟩ := held.finished index owner raw found
    exact ⟨install, logOwnerSame_sub _ _ same install mem, handle⟩

end Template

/-! ## Whole World runs of the decorated known client -/

section Clients
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {n : Nat} {KemSK P : Type} {ι : Type} {base : OracleSpec ι}
variable {R Error Value Out E : Type} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Owner Bridge on actual runs (clause 5 and F2): on every World-run outcome of the decorated known client, the final native transcript, the final entry state and the final install log satisfy `OwnerBridge`. -/
theorem ghost_owner_bridge {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (target : Fin budget.accept × Fin budget.capacity) (w₀ : World n)
    (r : Outcome (EA n source KemSK P × Log n) (Value × Out) × World n)
    (supported : r ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup
      codec route) (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId target)).run w₀))
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (reached : r.1 = some finished) :
    OwnerBridge finished.2.1.2.transcript finished.2.2.1.entry finished.2.2.2 := by
  obtain ⟨initial, prepared, w, held⟩ := ghost_inv configuration bounds first second budget previous ensureInit identityIndex
    serverKeyId codec route target (fun _ _ transcript e _ => OwnerBridge transcript e.1.entry e.2)
    (fun _ _ _ => owner_start _)
    (fun initial prepared query transcript e w held y hy => owner_core setup checks configuration.agreement.representation
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
      configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame _ query transcript e w held y hy)
    (fun initial prepared query transcript e w quiet held y hy => owner_quiet setup checks
      configuration.agreement.representation (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      initial.credential configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame _ query quiet transcript e w held y hy)
    (fun _ _ transcript e _ secrecy reply held => owner_secret transcript e.1.entry e.2 secrecy reply held)
    w₀ r supported finished reached
  exact held

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.LogOwnerSame' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.LogOwnerSame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.logOwnerSame_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.logOwnerSame_mem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.logOwnerSame_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.logOwnerSame_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.logOwnerSame_sub' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.logOwnerSame_sub

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.countP_le_one_eq' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.countP_le_one_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.resultOption_none' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.resultOption_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FinishEntry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FinishEntry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishEntry_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishEntry_lt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishEntry_append' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishEntry_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishEntry_old' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishEntry_old

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_finish_query' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_finish_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.OwnerBridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.OwnerBridge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.owner_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.owner_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ownerBridge_find' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ownerBridge_find

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.owner_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.owner_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.owner_install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.owner_install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.owner_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.owner_secret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.family_owner_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.family_owner_up

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_owner_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_owner_other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_build_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_build_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_owner_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.template_owner_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_owner_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_owner_other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_owner_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.step_owner_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_owner_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_owner_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_build_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_build_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_owner_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_owner_other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_owner_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_owner_up

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.owner_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.owner_core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.owner_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.owner_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_owner_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_owner_bridge
