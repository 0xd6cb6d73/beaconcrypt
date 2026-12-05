-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownCount
/-! Whole-run in-flight invariant and distinct-Message count of the decorated known client (A-FA-17 step V1, second half).

On the decorated state `State × Log` (template level) and `EA × Log` (environment level) the run invariant is: every live Server token's reference has been received (`FlightRefs`) and every logged install is anchored at the current state (`Anchored`). The potential is the number of distinct atom Messages received so far plus one while the early provider phase is still unset (`slack`).

* Every decorated template query keeps the invariant; only a Finish query can raise the potential, by at most one (`ghost_template_step`): quiet callbacks keep the in-flight list, Build prepends only an already received reference, Accept prepends an atom key only while setting the phase (`WK.Count.world_accept_step`), and Finish prepends at most one key (`WK.Count.ghost_finish_step`).
* The same holds for the annotated low query, the environment step (at most one low Finish query per native Finish command, `lower_finish`) and the gated native interpreter (only native Finish commands, `coreKind = 5`).
* Under `bounded : ∀ publication, Respects .P budget (first publication)` the wrapped compiled program issues at most `budget.finish` native Finish commands (`RegistrationNativeLedgerCaps.wrap_bound`), so on every supported outcome of `ghostWork` the final in-flight list has at most `1 + budget.cap 5` distinct atom Messages and every logged install is anchored (`ghost_work_count`, `ghost_work_anchored`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA Env atomMessages slotOf)

/-! ## Distinct atom Messages -/

theorem eraseDups_snoc {α : Type} [BEq α] [LawfulBEq α] (l : List α) (m : α) :
    (l ++ [m]).eraseDups.length = l.eraseDups.length + (if m ∈ l then 0 else 1) := by
  by_cases mem : m ∈ l
  · simp [List.eraseDups_append, List.removeAll, mem]
  · simp [List.eraseDups_append, List.removeAll, mem, List.eraseDups_cons]

/-- The number of distinct atom Messages of an in-flight list (the D2 slot formula's index range). -/
def keyCount (keys : List Key) : Nat := (atomMessages keys.reverse).eraseDups.length

theorem keyCount_cons (key : Key) (keys : List Key) :
    keyCount (key :: keys) = keyCount keys +
      (match key.word with
        | .atom => if message key ∈ atomMessages keys.reverse then 0 else 1
        | .literal _ => 0) := by
  unfold keyCount
  rw [List.reverse_cons, atomMessages_append]
  cases word : key.word with
  | atom =>
    have single : atomMessages [key] = [message key] := by simp only [atomMessages, List.filterMap_cons, word,
      List.filterMap_nil]
    rw [single, eraseDups_snoc]
  | literal value =>
    have single : atomMessages [key] = [] := by simp only [atomMessages, List.filterMap_cons, word, List.filterMap_nil]
    rw [single, List.append_nil, Nat.add_zero]

theorem keyCount_cons_le (key : Key) (keys : List Key) : keyCount (key :: keys) ≤ keyCount keys + 1 := by
  rw [keyCount_cons]
  split
  · split <;> omega
  · omega

theorem keyCount_cons_literal (key : Key) (keys : List Key) (literal : key.word ≠ .atom) :
    keyCount (key :: keys) = keyCount keys := by
  rw [keyCount_cons]
  split
  · rename_i atom
    exact absurd atom literal
  · rfl

theorem keyCount_cons_mem (key : Key) (keys : List Key) (mem : key ∈ keys) :
    keyCount (key :: keys) = keyCount keys := by
  rw [keyCount_cons]
  split
  · rename_i atom
    have member : message key ∈ atomMessages keys.reverse :=
      List.mem_filterMap.mpr ⟨key, List.mem_reverse.mpr mem, by simp only [atom]⟩
    simp only [member, ite_true, Nat.add_zero]
  · rfl

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-! ## Run invariant and potential -/

/-- One while the early provider phase is unset. -/
def slack (e : State n mlSource KemSK P) : Nat := if e.provider.2.isSome then 0 else 1

theorem slack_mono (before after : State n mlSource KemSK P) (mono : Mono before after) : slack after ≤ slack before := by
  unfold slack
  cases set : before.provider.2.isSome
  · split <;> simp
  · have flipped : after.provider.2.isSome = true := mono set
    simp [flipped]

/-- The template-level run invariant: live references received and the install log anchored. -/
def TInv (s : State n mlSource KemSK P × Log n) : Prop := FlightRefs s.1 ∧ ∀ install ∈ s.2, Anchored s.1 install

/-- The template-level potential: distinct atom Messages received plus the unset-phase slack. -/
def TPot (s : State n mlSource KemSK P × Log n) : Nat := keyCount s.1.inFlight + slack s.1

/-- A step that keeps the live store, the in-flight list and the log and never clears the phase keeps the invariant and does not raise the potential. -/
theorem calm_step (before after : State n mlSource KemSK P × Log n) (inv : TInv before)
    (front : after.1.front = before.1.front) (flight : after.1.inFlight = before.1.inFlight)
    (mono : Mono before.1 after.1) (log : after.2 = before.2) :
    TInv after ∧ TPot after ≤ TPot before := by
  refine ⟨⟨refs_grow before.1 after.1 inv.1 front (fun key present => flight ▸ present), fun install mem => ?_⟩, ?_⟩
  · exact anchored_same before.1 after.1 install flight (inv.2 install (log ▸ mem))
  · unfold TPot
    rw [flight]
    have := slack_mono _ _ mono
    omega


theorem tap_const_support {σ L α ι' : Type} {spec' : OracleSpec ι'} (work : StateT σ (OracleComp spec') α)
    (s : σ × L) (y : α × σ × L) (mem : y ∈ support ((tap work fun _ _ log => log).run s)) :
    ∃ r ∈ support (work.run s.1), y = (r.1, (r.2, s.2)) := by
  simp only [tap, StateT.run, support_map] at mem
  obtain ⟨r, called, rfl⟩ := mem
  exact ⟨r, called, rfl⟩

theorem count_support_mem {ι ι' α : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) (oa : OracleComp spec α) (y : α) (mem : y ∈ support (simulateQ impl oa)) :
    y ∈ support oa :=
  count_support_simulate impl oa mem

theorem map_post {σ α β ι' : Type} {spec' : OracleSpec ι'} (work : StateT σ (OracleComp spec') α) (f : α → β) (s : σ)
    (post : σ → Prop) (holds : ∀ y ∈ support (work.run s), post y.2) :
    ∀ y ∈ support ((f <$> work).run s), post y.2 := by
  intro y hy
  rw [StateT.run_map, support_map] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact holds z hz

theorem pure_post {σ α ι' : Type} {spec' : OracleSpec ι'} (value : α) (s : σ) (post : σ → Prop) (holds : post s) :
    ∀ y ∈ support ((pure value : StateT σ (OracleComp spec') α).run s), post y.2 := by
  intro y hy
  rw [StateT.run_pure, mem_support_pure_iff] at hy
  subst hy
  exact holds

theorem tap_const_post {σ L α ι' : Type} {spec' : OracleSpec ι'} (work : StateT σ (OracleComp spec') α) (s : σ × L)
    (post : σ × L → Prop) (holds : ∀ r ∈ support (work.run s.1), post (r.2, s.2)) :
    ∀ y ∈ support ((tap work fun _ _ log => log).run s), post y.2 := by
  intro y hy
  obtain ⟨r, called, rfl⟩ := tap_const_support work s y hy
  exact holds r called

/-- A low Finish query. -/
def finishLow : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain → Bool
  | .inl (.inr (.finish _ _)) => true
  | _ => false

/-- A Finish query of the indexed template. -/
def finishQuery {n : Nat} {mlSource : RegistrationNativeMldsa.Source} :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain → Bool
  | .inl (_, low) => finishLow low
  | _ => false

/-- A native Finish command. -/
def finishNative : RegistrationNativeInterface.Spec.Domain → Bool
  | .inr (.finish _ _) => true
  | _ => false

/-- The ledger compiler's lowering issues a low Finish query only for a native Finish command, and at most one. -/
theorem lower_finish (query : RegistrationNativeInterface.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query).IsQueryBoundP (fun low => finishLow low = true)
      (if finishNative query then 1 else 0) := by
  rcases query with coin | command
  · simp [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery,
      finishLow, finishNative, isQueryBoundP_query_iff]
  · cases command <;> simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
    all_goals repeat first
      | split
      | simp_all [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, finishLow, finishNative, isQueryBoundP_query_iff]

/-- An Accept frame keeps the invariant and does not raise the potential: an atom key is paid for by the slack. -/
theorem accept_pot (s : State n mlSource KemSK P × Log n) (inv : TInv s) (after : State n mlSource KemSK P)
    (post : AcceptPost s.1 after) : TInv (after, s.2) ∧ TPot (after, s.2) ≤ TPot s := by
  obtain ⟨refs, mono, once⟩ := post
  have grown : Grows s.1 after := by
    rcases once with same | ⟨key, grown, -⟩
    · exact ⟨[], by rw [same, List.nil_append]⟩
    · exact ⟨[key], by rw [grown, List.singleton_append]⟩
  refine ⟨⟨refs, fun install mem => anchored_grows _ _ install grown (inv.2 install mem)⟩, ?_⟩
  unfold TPot
  have slackLe := slack_mono _ _ mono
  rcases once with same | ⟨key, grown, atom⟩
  · change keyCount after.inFlight + slack after ≤ keyCount s.1.inFlight + slack s.1
    rw [same]
    omega
  · change keyCount after.inFlight + slack after ≤ keyCount s.1.inFlight + slack s.1
    rw [grown]
    by_cases word : key.word = .atom
    · obtain ⟨cleared, flipped⟩ := atom word
      have before : slack s.1 = 1 := by unfold slack; rw [cleared]; rfl
      have after' : slack after = 0 := by
        unfold slack
        simp only [show after.provider.2.isSome = true from flipped, ite_true]
      have := keyCount_cons_le key s.1.inFlight
      omega
    · rw [keyCount_cons_literal key _ word]
      omega

/-- A Finish frame keeps the invariant and raises the potential by at most one. -/
theorem finish_pot (s z : State n mlSource KemSK P × Log n) (inv : TInv s) (post : FinishPost s z) :
    TInv z ∧ TPot z ≤ TPot s + 1 := by
  obtain ⟨front, mono, flight, anchored⟩ := post
  have slackLe := slack_mono _ _ mono
  rcases flight with same | ⟨key, grown⟩
  · refine ⟨⟨refs_grow s.1 z.1 inv.1 front (fun key present => same ▸ present), anchored⟩, ?_⟩
    unfold TPot
    rw [same]
    omega
  · refine ⟨⟨refs_grow s.1 z.1 inv.1 front (fun other present => by rw [grown]; exact List.mem_cons_of_mem _ present),
      anchored⟩, ?_⟩
    unfold TPot
    rw [grown]
    have := keyCount_cons_le key s.1.inFlight
    omega



section Template
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

local notation "GT" => ghostTemplate (n := n) (mlSource := mlSource) setup checks representation created selected pairs publicKey challenge writer credential
  view failure allocation reserveRegistration reservePeer erased helper
local notation "TS" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.templateService (n := n) (mlSource := mlSource) setup checks representation created selected pairs publicKey challenge writer
  credential view failure allocation reserveRegistration reservePeer erased helper (slotOf false)
local notation "FAM" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family (n := n) (mlSource := mlSource) setup checks representation created selected pairs publicKey challenge writer credential view
  failure allocation reserveRegistration reservePeer erased helper (slotOf false)
local notation "QU" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet (n := n) (mlSource := mlSource) setup checks representation created selected pairs publicKey challenge writer

/-- A quiet low query of the decorated template keeps the invariant and does not raise the potential. -/
theorem quiet_template_step (selectedAccept ordinal : Nat) (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (rootFree : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.QuietQuery low)
    (decorated : GT selectedAccept (.inl (ordinal, low)) = tap (TS selectedAccept (.inl (ordinal, low))) fun _ _ log => log)
    (plain : ∀ exposed, FAM exposed low = QU low rootFree)
    (s : State n mlSource KemSK P × Log n) (inv : TInv s) :
    ∀ y ∈ support ((GT selectedAccept (.inl (ordinal, low))).run s), TInv y.2 ∧ TPot y.2 ≤ TPot s := by
  intro y hy
  rw [decorated] at hy
  obtain ⟨r, called, rfl⟩ := tap_const_support _ s y hy
  change r ∈ support ((FAM _ low).run s.1) at called
  rw [plain] at called
  obtain ⟨front, flight, mono⟩ := world_quiet_step setup checks representation created selected pairs publicKey challenge
    writer low rootFree s.1 r called
  exact calm_step s _ inv front flight mono rfl

/-- A post query of the decorated template keeps the invariant and does not raise the potential. -/
theorem post_template_step (selectedAccept : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post.Domain)
    (s : State n mlSource KemSK P × Log n) (inv : TInv s) :
    ∀ y ∈ support ((GT selectedAccept (.inr (.inr query))).run s), TInv y.2 ∧ TPot y.2 ≤ TPot s := by
  intro y hy
  obtain ⟨r, called, rfl⟩ := tap_const_support _ s y hy
  change r ∈ support ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.post setup checks representation created selected pairs publicKey challenge writer query).run s.1)
    at called
  rcases query with coin | (⟨key, message⟩ | bytes)
  · change r ∈ support ((QU (.inl (.inl coin)) trivial).run s.1) at called
    obtain ⟨front, flight, mono⟩ := world_quiet_step setup checks representation created selected pairs publicKey challenge
      writer (.inl (.inl coin)) trivial s.1 r called
    exact calm_step s _ inv front flight mono rfl
  · change r ∈ support ((QU (.inl (.inr (.hmac key message))) trivial).run s.1) at called
    obtain ⟨front, flight, mono⟩ := world_quiet_step setup checks representation created selected pairs publicKey challenge
      writer (.inl (.inr (.hmac key message))) trivial s.1 r called
    exact calm_step s _ inv front flight mono rfl
  · change r ∈ support ((QU (.inl (.inr (.hash bytes))) trivial).run s.1) at called
    obtain ⟨front, flight, mono⟩ := world_quiet_step setup checks representation created selected pairs publicKey challenge
      writer (.inl (.inr (.hash bytes))) trivial s.1 r called
    exact calm_step s _ inv front flight mono rfl

/-- The Get query of the decorated template keeps the state. -/
theorem get_template_step (selectedAccept : Nat) (s : State n mlSource KemSK P × Log n) (inv : TInv s) :
    ∀ y ∈ support ((GT selectedAccept (.inr (.inl ()))).run s), TInv y.2 ∧ TPot y.2 ≤ TPot s := by
  intro y hy
  obtain ⟨r, called, rfl⟩ := tap_const_support _ s y hy
  change r ∈ support (pure (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots s.1, s.1) :
      OracleComp (PqxdhRecordLiftInterface.EnvEffects n) _) at called
  rw [mem_support_pure_iff] at called
  subst called
  exact calm_step s _ inv rfl rfl (mono_refl _) rfl

/-- The World Accept family callback (raw Init parse, then the World Accept) is an Accept frame. -/
theorem accept_family_step (exposed : Bool) (raw : Slice U8) (e : State n mlSource KemSK P) (prior : FlightRefs e) :
    ∀ r ∈ support ((FAM exposed (.inl (.inr (.accept raw)))).run e), AcceptPost e r.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family]
  split
  · exact pure_post _ e _ (accept_post_refl e prior)
  · exact map_post _ _ e _ (world_accept_step setup.source setup.hmac _ setup.source.crypto mlSource.verify reserveRegistration
      (server_old setup checks representation _ selected pairs publicKey challenge exposed) _ e prior)

/-- The decorated Accept query keeps the invariant and does not raise the potential. -/
theorem accept_template_step (selectedAccept ordinal : Nat) (raw : Slice U8)
    (s : State n mlSource KemSK P × Log n) (inv : TInv s) :
    ∀ y ∈ support ((GT selectedAccept (.inl (ordinal, .inl (.inr (.accept raw))))).run s), TInv y.2 ∧ TPot y.2 ≤ TPot s := by
  have family : ∀ r ∈ support ((TS selectedAccept (.inl (ordinal, .inl (.inr (.accept raw))))).run s.1), AcceptPost s.1 r.2 :=
    accept_family_step setup checks representation created selected pairs publicKey challenge writer credential view failure
      allocation reserveRegistration reservePeer erased helper _ raw s.1 inv.1
  exact tap_const_post _ s (fun after => TInv after ∧ TPot after ≤ TPot s)
    (fun r called => accept_pot s inv r.2 (family r called))

/-- The decorated Build query keeps the invariant and does not raise the potential: it prepends only an already received reference. -/
theorem build_template_step (selectedAccept ordinal session : Nat) (payload : Option (Slice U8))
    (s : State n mlSource KemSK P × Log n) (inv : TInv s) :
    ∀ y ∈ support ((GT selectedAccept (.inl (ordinal, .inl (.inr (.build session payload))))).run s),
      TInv y.2 ∧ TPot y.2 ≤ TPot s := by
  intro y hy
  have anchoredB := ghost_build_anchored setup checks representation created selected pairs publicKey challenge writer
    credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept ordinal session payload s y
    hy inv.2
  simp only [ghostTemplate, tap, StateT.run, support_map] at hy
  obtain ⟨r, mem, rfl⟩ := hy
  change r ∈ support (((fun result => RegistrationNativeRawAdapter.responseOption
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result)) <$>
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build (slotOf false) setup credential view failure allocation erased reservePeer helper writer setup.hmac session
      (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))).run s.1) at mem
  rw [StateT.run_map, support_map] at mem
  obtain ⟨q, built, rfl⟩ := mem
  obtain ⟨refs, provider, flight⟩ := world_build_step _ setup credential view failure allocation erased reservePeer helper writer
    setup.hmac session _ s.1 inv.1 q built
  refine ⟨⟨refs, anchoredB.2⟩, ?_⟩
  unfold TPot
  have sameSlack : slack q.2 = slack s.1 := by unfold slack; rw [provider]
  change keyCount q.2.inFlight + slack q.2 ≤ keyCount s.1.inFlight + slack s.1
  rw [flight, sameSlack]
  rcases take_received session s.1 inv.1 with same | ⟨key, grown, received⟩
  · rw [same]
  · rw [grown, keyCount_cons_mem key _ received]

/-- The decorated Finish query keeps the invariant and raises the potential by at most one. -/
theorem finish_template_step (selectedAccept ordinal owner : Nat) (raw : Slice U8)
    (s : State n mlSource KemSK P × Log n) (inv : TInv s) :
    ∀ y ∈ support ((GT selectedAccept (.inl (ordinal, .inl (.inr (.finish owner raw))))).run s),
      TInv y.2 ∧ TPot y.2 ≤ TPot s + 1 := by
  intro y hy
  simp only [ghostTemplate, StateT.run_map, support_map] at hy
  obtain ⟨z, finished, rfl⟩ := hy
  exact finish_pot s z.2 inv (ghost_finish_step setup.hmac _ (beacon_old setup selected pairs publicKey challenge _) setup _ owner _
    s inv.2 z finished)

/-- Every decorated template query keeps the run invariant, and only a Finish query raises the potential, by at most one. -/
theorem ghost_template_step (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (s : State n mlSource KemSK P × Log n) (inv : TInv s) :
    ∀ y ∈ support ((GT selectedAccept query).run s),
      TInv y.2 ∧ TPot y.2 ≤ TPot s + (if finishQuery query then 1 else 0) := by
  intro y hy
  have weaken : TInv y.2 ∧ TPot y.2 ≤ TPot s → TInv y.2 ∧ TPot y.2 ≤ TPot s + (if finishQuery query then 1 else 0) :=
    fun step => ⟨step.1, Nat.le_trans step.2 (Nat.le_add_right _ _)⟩
  rcases query with ⟨ordinal, (coin | command) | oversized⟩ | (get | post)
  · exact weaken (quiet_template_step setup checks representation created selected pairs publicKey challenge writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept ordinal _ (by exact trivial)
      (by rfl) (fun _ => by rfl) s inv y hy)
  · cases command
    case accept raw =>
      exact weaken (accept_template_step setup checks representation created selected pairs publicKey challenge writer
        credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept ordinal raw s inv y hy)
    case build session payload =>
      exact weaken (build_template_step setup checks representation created selected pairs publicKey challenge writer
        credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept ordinal session payload
        s inv y hy)
    case finish owner raw =>
      exact finish_template_step setup checks representation created selected pairs publicKey challenge writer
        credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept ordinal owner raw s inv y hy
    all_goals
      exact weaken (quiet_template_step setup checks representation created selected pairs publicKey challenge writer credential
        view failure allocation reserveRegistration reservePeer erased helper selectedAccept ordinal _ (by exact trivial)
        (by rfl) (fun _ => by rfl) s inv y hy)
  · cases oversized
    all_goals
      exact weaken (quiet_template_step setup checks representation created selected pairs publicKey challenge writer credential
        view failure allocation reserveRegistration reservePeer erased helper selectedAccept ordinal _ (by exact trivial)
        (by rfl) (fun _ => by rfl) s inv y hy)
  · exact weaken (get_template_step setup checks representation created selected pairs publicKey challenge writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept s inv y hy)
  · exact weaken (post_template_step setup checks representation created selected pairs publicKey challenge writer credential
      view failure allocation reserveRegistration reservePeer erased helper selectedAccept post s inv y hy)

end Template


/-! ## Environment levels -/

/-- The environment-level run invariant (on the entry coordinate and the log). -/
def WInv (s : EA n mlSource KemSK P × Log n) : Prop := TInv (s.1.entry, s.2)

/-- The environment-level potential. -/
def WPot (s : EA n mlSource KemSK P × Log n) : Nat := TPot (s.1.entry, s.2)

/-- Entry live store, in-flight list, provider and log unchanged. -/
def Settled (before after : EA n mlSource KemSK P × Log n) : Prop :=
  after.1.entry.front = before.1.entry.front ∧ after.1.entry.inFlight = before.1.entry.inFlight ∧
    after.1.entry.provider = before.1.entry.provider ∧ after.2 = before.2

theorem settled_step (before after : EA n mlSource KemSK P × Log n) (inv : WInv before) (settled : Settled before after) :
    WInv after ∧ WPot after ≤ WPot before := by
  obtain ⟨front, flight, provider, log⟩ := settled
  exact calm_step (before.1.entry, before.2) (after.1.entry, after.2) inv front flight
    (fun flipped => by unfold Flipped at flipped ⊢; change after.1.entry.provider.2.isSome = true; rw [provider]; exact flipped) log

section Step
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

/-- One annotated low query of the decorated environment keeps the invariant and raises the potential only on a low Finish query, by at most one. -/
theorem ghost_annotated_step (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (s : EA n mlSource KemSK P × Log n) (inv : WInv s) :
    ∀ y ∈ support ((ghostAnnotated setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared query).run s),
      WInv y.2 ∧ WPot y.2 ≤ WPot s + (if finishLow query then 1 else 0) := by
  intro y hy
  simp only [ghostAnnotated, StateT.run_bind, StateT.run_map, StateT.run_get, StateT.run_modify, pure_bind, map_pure,
    bind_pure_comp, support_map, Set.mem_image] at hy
  obtain ⟨r, served, rfl⟩ := hy
  simp only [ghostServiceA, ghostZoom, StateT.run, support_map] at served
  obtain ⟨t, templated, rfl⟩ := served
  exact ghost_template_step setup checks representation s.1.created selected prepared.pairs prepared.publicKey prepared.challenge
    writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept _ (s.1.entry, s.2) inv
    t templated


/-- One environment step of the decorated environment keeps the invariant and raises the potential only on a native Finish command, by at most one. -/
theorem ghost_step_step (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (command : RegistrationNativeEntropyInterface.EnvSpec.Domain) (s : EA n mlSource KemSK P × Log n) (inv : WInv s) :
    ∀ y ∈ support ((ghostStep setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared command).run s),
      WInv y.2 ∧ WPot y.2 ≤ WPot s + (if finishNative (.inr command.val) then 1 else 0) := by
  unfold ghostStep
  exact count_potential _ WInv WPot (fun low => finishLow low = true)
    (fun query state prior => ghost_annotated_step setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared query state prior)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val)) _ (lower_finish (.inr command.val)) s inv

end Step

theorem settled_refl (s : EA n mlSource KemSK P × Log n) : Settled s s := ⟨rfl, rfl, rfl, rfl⟩

theorem settled_trans (a b c : EA n mlSource KemSK P × Log n) (first : Settled a b) (second : Settled b c) : Settled a c :=
  ⟨second.1.trans first.1, second.2.1.trans first.2.1, second.2.2.1.trans first.2.2.1, second.2.2.2.trans first.2.2.2⟩

section Native
variable {Failure : Type}

/-- The gated post step only runs the reservation. -/
theorem gated_post_settled (reserve : Nat → StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure))
    (reserved : ∀ amount s, ∀ y ∈ support ((reserve amount).run s), Settled s y.2)
    (query : RegistrationNativeInterface.Spec.Domain) (reply : RegistrationNativeInterface.Spec.Range query)
    (s : EA n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((RegistrationNativePlatformGatedNativeEntropy.post (n := n) reserve query reply).run s), Settled s y.2 := by
  have gated : ∀ {A : Type} (size : A → Nat) (output : Option A),
      ∀ y ∈ support ((RegistrationNativePlatformGatedRecordInterface.closed (n := n)
        (RegistrationNativePlatformOrdinaryGate.gate reserve size output)).run s), Settled s y.2 := by
    intro A size output y hy
    have inner := count_support_mem _ _ y hy
    cases output with
    | none =>
      simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_pure, mem_support_pure_iff] at inner
      subst inner
      exact settled_refl s
    | some value =>
      simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_bind, mem_support_bind_iff] at inner
      obtain ⟨r, called, rest⟩ := inner
      have first := reserved _ s r called
      split at rest
      all_goals
        simp only [StateT.run_pure, mem_support_pure_iff] at rest
        subst rest
        exact first
  unfold RegistrationNativePlatformGatedNativeEntropy.post
  split
  · exact gated _ _
  · exact gated _ _
  · intro y hy
    simp only [StateT.run_pure, mem_support_pure_iff] at hy
    subst hy
    exact settled_refl s

theorem environment_step_run {E : Type} (env : RegistrationNativeEntropyInterface.Environment n E)
    (query : RegistrationNativeEntropyInterface.EnvQuery) (s : E) :
    (RegistrationNativeEntropyWorld.environmentStep env query).run s =
      simulateQ PqxdhRecordLiftInterface.effectLift ((env.step query).run s) := rfl

/-- The record-World native interpreter: environment commands run the environment step, every other query keeps the state. -/
theorem entropy_native_step (env : RegistrationNativeEntropyInterface.Environment n (EA n mlSource KemSK P × Log n))
    (stepped : ∀ command s, WInv s → ∀ y ∈ support ((env.step command).run s),
      WInv y.2 ∧ WPot y.2 ≤ WPot s + (if finishNative (.inr command.val) then 1 else 0))
    (query : RegistrationNativeInterface.Spec.Domain) (s : EA n mlSource KemSK P × Log n) (inv : WInv s) :
    ∀ y ∈ support ((RegistrationNativeEntropyWorld.native env query).run s),
      WInv y.2 ∧ WPot y.2 ≤ WPot s + (if finishNative query then 1 else 0) := by
  intro y hy
  have kept : y.2 = s → WInv y.2 ∧ WPot y.2 ≤ WPot s + (if finishNative query then 1 else 0) := by
    intro same
    rw [same]
    exact ⟨inv, Nat.le_add_right _ _⟩
  rcases query with coin | command
  · exact kept (lift_state _ _ y hy)
  · cases command
    case create edPin mlPin keyId =>
      simp only [RegistrationNativeEntropyWorld.native] at hy
      rw [environment_step_run] at hy
      exact stepped ⟨.create edPin mlPin keyId, trivial⟩ s inv y (count_support_mem _ _ y hy)
    case bundle owner =>
      simp only [RegistrationNativeEntropyWorld.native] at hy
      rw [environment_step_run] at hy
      exact stepped ⟨.bundle owner, trivial⟩ s inv y (count_support_mem _ _ y hy)
    case accept raw =>
      simp only [RegistrationNativeEntropyWorld.native] at hy
      rw [environment_step_run] at hy
      exact stepped ⟨.accept raw, trivial⟩ s inv y (count_support_mem _ _ y hy)
    case build session payload =>
      simp only [RegistrationNativeEntropyWorld.native] at hy
      rw [environment_step_run] at hy
      exact stepped ⟨.build session payload, trivial⟩ s inv y (count_support_mem _ _ y hy)
    case finish owner raw =>
      simp only [RegistrationNativeEntropyWorld.native] at hy
      rw [environment_step_run] at hy
      exact stepped ⟨.finish owner raw, trivial⟩ s inv y (count_support_mem _ _ y hy)
    case hmac key message =>
      simp only [RegistrationNativeEntropyWorld.native] at hy
      rw [environment_step_run] at hy
      exact stepped ⟨.hmac key message, trivial⟩ s inv y (count_support_mem _ _ y hy)
    all_goals exact kept (lift_state _ _ y hy)

/-- The gated native interpreter keeps the invariant and raises the potential only on a native Finish command (`coreKind = 5`), by at most one. -/
theorem gated_native_step (env : RegistrationNativeEntropyInterface.Environment n (EA n mlSource KemSK P × Log n))
    (reserve : Nat → StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure))
    (stepped : ∀ command s, WInv s → ∀ y ∈ support ((env.step command).run s),
      WInv y.2 ∧ WPot y.2 ≤ WPot s + (if finishNative (.inr command.val) then 1 else 0))
    (reserved : ∀ amount s, ∀ y ∈ support ((reserve amount).run s), Settled s y.2)
    (query : RegistrationNativeInterface.Spec.Domain) (s : EA n mlSource KemSK P × Log n) (inv : WInv s) :
    ∀ y ∈ support ((RegistrationNativePlatformGatedNativeEntropy.native env reserve query).run s),
      WInv y.2 ∧ WPot y.2 ≤ WPot s + (if RegistrationNativeLedgerCaps.coreKind query = 5 then 1 else 0) := by
  intro y hy
  simp only [RegistrationNativePlatformGatedNativeEntropy.native, StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨middle, ran, posted⟩ := hy
  obtain ⟨inv', pot⟩ := entropy_native_step env stepped query s inv middle ran
  obtain ⟨inv'', pot'⟩ := settled_step middle.2 y.2 inv' (gated_post_settled reserve reserved query middle.1 middle.2 y posted)
  refine ⟨inv'', ?_⟩
  have bump : (if finishNative query then 1 else 0) ≤ (if RegistrationNativeLedgerCaps.coreKind query = 5 then 1 else 0) := by
    rcases query with coin | command
    · simp [finishNative]
    · cases command
      case finish owner raw => rfl
      all_goals simp [finishNative]
  omega

end Native


/-- Under the count bound every received atom Key has a hidden slot (the D2 formula's index is below the size). -/
theorem slotOf_isSome_of_count (e : State n mlSource KemSK P) (key : Key) (mem : key ∈ e.inFlight) (atom : key.word = .atom)
    (room : keyCount e.inFlight ≤ n) : ∃ slot, slotOf true e key = some slot := by
  have member : message key ∈ (atomMessages e.inFlight.reverse).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨key, List.mem_reverse.mpr mem, by simp only [atom]⟩)
  have lt : (atomMessages e.inFlight.reverse).eraseDups.idxOf (message key) < n :=
    Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr member) room
  refine ⟨⟨_, lt⟩, ?_⟩
  unfold slotOf
  simp only [atom, lt, ↓reduceDIte]

/-! ## Whole run -/

theorem ghost_reserve_settled {Failure : Type} (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (amount : Nat) (s : EA n mlSource KemSK P × Log n) :
    ∀ y ∈ support ((ghostReserve reserveFrame amount).run s), Settled s y.2 := by
  intro y hy
  simp only [ghostReserve, StateT.run, support_map] at hy
  obtain ⟨r, reserved, rfl⟩ := hy
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA, support_map] at reserved
  obtain ⟨q, -, rfl⟩ := reserved
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The startup environment state: no live session, nothing received, empty log. -/
theorem count_start_inv (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource) :
    WInv (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, ([] : Log n)) ∧
      WPot (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, ([] : Log n)) ≤ 1 := by
  refine ⟨⟨cold_flight_refs (KemSK := KemSK) (RegistrationNativeKemServerState.project initial.state) previous,
    fun install mem => by cases mem⟩, ?_⟩
  change keyCount [] + slack _ ≤ 1
  have empty : keyCount [] = 0 := rfl
  rw [empty]
  unfold slack
  split <;> omega

theorem finish_bill (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget) :
    (∑ full : Fin 14, PqxdhDeploymentCompileSecrecy.wrapCost bounds 5 full * budget.cap full) = budget.cap 5 := by
  simp [Fin.sum_univ_succ, PqxdhDeploymentCompileSecrecy.wrapCost, PqxdhDeploymentInterface.Budget.cap]

section Clients
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {ι : Type} {base : OracleSpec ι}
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
/-- Whole-run frame and count of the decorated known client (A-FA-17 step V1): under the original public budget, on every supported outcome the final entry state keeps every live reference received, every logged install is anchored there (its Key is in the final in-flight list and its recorded slot is the D2 formula there), and the final in-flight list has at most `1 + budget.cap 5` distinct atom Messages. -/
theorem ghost_work_count
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget
      (first publication))
    (target : Fin budget.accept × Fin budget.capacity)
    (result : RegistrationNativeEntropyRun.Outcome (EA n source KemSK P × Log n) (Value × Out))
    (supported : result ∈ support (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous
      ensureInit identityIndex serverKeyId target))
    (born : PqxdhRegistrationJointServerBirth.ClientCreated (Std.Array Std.U8 151#usize)) (inner : (Value × Out) × RegistrationNativeLedger.State) (final : EA n source KemSK P × Log n)
    (found : result = some (born, inner, final)) :
    FlightRefs final.1.entry ∧ (∀ install ∈ final.2, Anchored final.1.entry install) ∧
      keyCount final.1.entry.inFlight ≤ 1 + budget.cap 5 := by
  subst found
  unfold ghostWork at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨started, -, rest⟩ := supported
  cases started with
  | none =>
    simp only [mem_support_pure_iff, reduceCtorEq] at rest
  | some initial =>
    simp only [mem_support_bind_iff] at rest
    obtain ⟨prepared, -, rest⟩ := rest
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program, mem_support_bind_iff] at rest
    obtain ⟨outcome, ran, posted⟩ := rest
    simp only [RegistrationNativePlatformGatedNativeEntropy.program, support_map] at ran
    obtain ⟨r, ran, rfl⟩ := ran
    rcases r with ⟨⟨value, ledger⟩, state⟩
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep, support_map] at posted
    obtain ⟨output, -, same⟩ := posted
    simp only [Option.some.injEq, Prod.mk.injEq] at same
    obtain ⟨-, -, rfl⟩ := same
    have bound := RegistrationNativeLedgerCaps.wrap_bound setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds PqxdhDeploymentInterface.Mode.P
      (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public)) budget
      (RegistrationNativePlatformPublicAdapterInterface.compile_bound PqxdhDeploymentInterface.Mode.P budget (first initial.public)
        (bounded initial.public)) 5
    rw [finish_bill] at bound
    obtain ⟨startInv, startPot⟩ := count_start_inv previous initial
    obtain ⟨inv, pot⟩ := count_potential _ WInv WPot (fun query => RegistrationNativeLedgerCaps.coreKind query = 5)
      (fun query s prior => gated_native_step _ _
        (fun command s prior => ghost_step_step setup checks configuration.agreement.representation
          (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
          configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
          configuration.reserveRegistration configuration.reservePeer configuration.erased
          (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared command s
          prior)
        (fun amount s => ghost_reserve_settled configuration.reserveFrame amount s) query s prior)
      _ _ bound _ startInv _ ran
    refine ⟨inv.1, inv.2, ?_⟩
    change keyCount state.1.entry.inFlight + slack state.1.entry ≤ _ + budget.cap 5 at pot
    omega

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- STEP-G open items 1 and 2: on every supported outcome of the decorated known client every logged install is anchored at the final entry state (its Key has been received and its recorded install-time slot is the D2 formula on the final in-flight list). -/
theorem ghost_work_anchored
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget
      (first publication))
    (target : Fin budget.accept × Fin budget.capacity)
    (result : RegistrationNativeEntropyRun.Outcome (EA n source KemSK P × Log n) (Value × Out))
    (supported : result ∈ support (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous
      ensureInit identityIndex serverKeyId target))
    (born : PqxdhRegistrationJointServerBirth.ClientCreated (Std.Array Std.U8 151#usize))
    (inner : (Value × Out) × RegistrationNativeLedger.State) (final : EA n source KemSK P × Log n)
    (found : result = some (born, inner, final)) :
    ∀ install ∈ final.2, Anchored final.1.entry install :=
  (ghost_work_count configuration bounds first second budget previous ensureInit identityIndex serverKeyId bounded target
    result supported born inner final found).2.1

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The form V2 consumes: on a supported outcome, a logged install with an atom Key gets a hidden slot as soon as the size covers `1 + budget.cap 5`, and that slot is the one recorded at install time. -/
theorem ghost_work_slot
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget
      (first publication))
    (target : Fin budget.accept × Fin budget.capacity)
    (result : RegistrationNativeEntropyRun.Outcome (EA n source KemSK P × Log n) (Value × Out))
    (supported : result ∈ support (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous
      ensureInit identityIndex serverKeyId target))
    (born : PqxdhRegistrationJointServerBirth.ClientCreated (Std.Array Std.U8 151#usize))
    (inner : (Value × Out) × RegistrationNativeLedger.State) (final : EA n source KemSK P × Log n)
    (found : result = some (born, inner, final)) (install : Install n) (logged : install ∈ final.2)
    (atom : install.key.word = .atom) (room : 1 + budget.cap 5 ≤ n) :
    ∃ slot, slotOf true final.1.entry install.key = some slot ∧ install.slot = some slot := by
  obtain ⟨-, anchored, count⟩ := ghost_work_count configuration bounds first second budget previous ensureInit identityIndex
    serverKeyId bounded target result supported born inner final found
  obtain ⟨received, recorded⟩ := anchored install logged
  obtain ⟨slot, chosen⟩ := slotOf_isSome_of_count final.1.entry install.key received atom (Nat.le_trans count room)
  exact ⟨slot, chosen, recorded.trans chosen⟩

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.eraseDups_snoc' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.eraseDups_snoc

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.keyCount' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.keyCount

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.keyCount_cons' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.keyCount_cons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.keyCount_cons_le' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.keyCount_cons_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.keyCount_cons_literal' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.keyCount_cons_literal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.keyCount_cons_mem' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.keyCount_cons_mem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slack_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slack_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.TInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.TInv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.TPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.TPot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.calm_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.calm_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tap_const_support' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tap_const_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_support_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_support_mem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.map_post' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.map_post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.pure_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.pure_post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tap_const_post' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tap_const_post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishLow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishNative' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.lower_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.lower_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accept_pot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accept_pot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_pot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_pot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.quiet_template_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.quiet_template_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.post_template_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.post_template_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.get_template_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.get_template_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accept_family_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accept_family_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accept_template_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.accept_template_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.build_template_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.build_template_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_template_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_template_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_template_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_template_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.WInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.WInv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.WPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.WPot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Settled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Settled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.settled_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.settled_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_annotated_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_annotated_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_step_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_step_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.settled_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.settled_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.settled_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.settled_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.gated_post_settled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.gated_post_settled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.environment_step_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.environment_step_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entropy_native_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entropy_native_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.gated_native_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.gated_native_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slotOf_isSome_of_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slotOf_isSome_of_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_reserve_settled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_reserve_settled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_start_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_start_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_bill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_bill

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_work_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_work_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_work_anchored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_work_anchored

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_work_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_work_slot
