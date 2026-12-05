-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
import BeaconcryptCore.Computational.RegistrationNativeRecordViewCrypto
/-! Ghost slot map of the known World client (A-FA-17 step G, decision D10).

In the known World client (`WorldInterpreter.knownWork`) no kernel is hidden, so the record view's slot map is empty. The known-world statement instead evaluates the record event against the slots that the hidden client (`WorldInterpreter.work`) would assign. The hidden client assigns a slot at exactly two install sites: the Build completion (`slotOf true before ready.reference` at the pre-take entry state, `WorldInterpreterBuild.service`) and the Finish installation (`readySlot (slotOf true) before ready` at the state of the ready query, `WorldInterpreterLeaves.finishHandler`). The handle-to-Key association is not recoverable from the final view, so it is carried by a decorated known client:

* `ghostTemplate` is the known template service (`WorldInterpreter.templateService` at `slotOf false`) on the entry state extended by an install log. Every query runs the unchanged known service (`tap`); a Build query that publishes a peer appends `(.peer keyId, ready.reference, slotOf true before ready.reference)` for the token `ready` taken from the Build handle, and the Finish query runs the unchanged Finish client under `ghostFinishHandler`, whose ready query with a completed reference `r` appends `(.owner index, r.reference, slotOf true before r.reference)`. The replies and the entry-state transitions are those of the known client.
* `ghostServiceA`, `ghostAnnotated`, `ghostStep`, `ghostEnv`, `ghostReserve`, `ghostContinuation` and `ghostWork` mirror `serviceA`, `annotatedA`, `stepA`, `envA`, `reserveA`, `continuationA` and `workWith false` on the environment state `EA × Log`.
* `ghost_erase`: dropping the log gives exactly `knownWork`.
* `ghostSlots` is the D2 slot formula `slotOf true` on the final entry state at the most recently logged Key of a handle; `ghostView` is the record view with its slot map replaced by `ghostSlots`, and `ghostReal` is the ghost record-view distribution used by known_world and A-FA-19.
* Stability: `idx_eraseDups_append`, `idx_eraseDups_append_cons`, `slotOf_grows`, `slotOf_install`; an install entry is `Anchored` at a state when its Key is in the in-flight list and its recorded slot is the formula there; anchoring survives prepending (`anchored_grows`), and the Build install anchors its entry and every older anchored entry (`ghost_build_anchored`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open PqxdhRecordLiftInterface (EnvEffects WorldSpec Slot coinLift)
open RegistrationNativeSecretWord (Key)
open RegistrationNativeEntropyInterface (Environment)
open RegistrationNativeEntropyRun (Outcome)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (zeroRoots)
open RegistrationNativePlatformPublicAdapterArchivalKemFields (fields ephemeral)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State native take)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA Env slotOf atomMessages)

/-! ## First-occurrence index stability -/

/-- First-occurrence index stability (core `List.eraseDups` keeps first occurrences, `List.eraseDups_cons`): appending after a member does not move its index among the distinct elements. -/
theorem idx_eraseDups_append {α : Type} [BEq α] [LawfulBEq α] (l r : List α) (m : α) (mem : m ∈ l) :
    (l ++ r).eraseDups.idxOf m = l.eraseDups.idxOf m := by
  have inside : m ∈ l.eraseDups := List.mem_eraseDups.mpr mem
  rw [List.eraseDups_append, List.idxOf_append]
  simp only [inside, ite_true]

/-- The index of an element among the distinct elements of a list in which it occurs after `l` is its index among the distinct elements of `l` (the length of `l.eraseDups` when it is new). -/
theorem idx_eraseDups_append_cons {α : Type} [BEq α] [LawfulBEq α] (l r : List α) (m : α) :
    (l ++ m :: r).eraseDups.idxOf m = l.eraseDups.idxOf m := by
  by_cases mem : m ∈ l
  · exact idx_eraseDups_append l (m :: r) m mem
  · have absent : m ∉ l.eraseDups := fun inside => mem (List.mem_eraseDups.mp inside)
    rw [List.eraseDups_append, List.idxOf_append, List.idxOf_eq_length absent]
    simp [absent, List.removeAll, mem, List.eraseDups_cons]

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

theorem atomMessages_append (l r : List Key) : atomMessages (l ++ r) = atomMessages l ++ atomMessages r :=
  List.filterMap_append

/-- The hidden slot formula is unchanged when keys are prepended to the in-flight list of a state that already contains the reference. -/
theorem slotOf_grows (e e' : State n mlSource KemSK P) (key : Key) (fresh : List Key)
    (grown : e'.inFlight = fresh ++ e.inFlight) (mem : key ∈ e.inFlight) :
    slotOf true e' key = slotOf true e key := by
  cases word : key.word with
  | literal value => simp only [slotOf, word]
  | atom =>
    have member : message key ∈ atomMessages e.inFlight.reverse :=
      List.mem_filterMap.mpr ⟨key, List.mem_reverse.mpr mem, by simp only [word]⟩
    have same : (atomMessages e'.inFlight.reverse).eraseDups.idxOf (message key) =
        (atomMessages e.inFlight.reverse).eraseDups.idxOf (message key) := by
      rw [grown, List.reverse_append, atomMessages_append]
      exact idx_eraseDups_append _ _ _ member
    simp only [slotOf, word, same]

/-- The hidden slot formula at an install that prepends its own reference (and possibly later keys) equals the formula before the install, whether or not the reference was already received. -/
theorem slotOf_install (e e' : State n mlSource KemSK P) (key : Key) (fresh : List Key)
    (grown : e'.inFlight = fresh ++ key :: e.inFlight) :
    slotOf true e' key = slotOf true e key := by
  cases word : key.word with
  | literal value => simp only [slotOf, word]
  | atom =>
    have shape : atomMessages e'.inFlight.reverse =
        atomMessages e.inFlight.reverse ++ message key :: atomMessages fresh.reverse := by
      rw [grown, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
        atomMessages_append]
      simp only [atomMessages, List.filterMap_cons, word]
    have same : (atomMessages e'.inFlight.reverse).eraseDups.idxOf (message key) =
        (atomMessages e.inFlight.reverse).eraseDups.idxOf (message key) := by
      rw [shape]
      exact idx_eraseDups_append_cons _ _ _
    simp only [slotOf, word, same]

/-! ## Install log -/

/-- One install-site record of the decorated known client: the record handle, the key-schedule reference handed to the hidden slot choice, and the slot `slotOf true` gives it at that install. -/
structure Install (n : Nat) where
  handle : PqxdhDeploymentInterface.Handle
  key : Key
  slot : Option (Slot n)

/-- The install log, most recent install first. -/
abbrev Log (n : Nat) := List (Install n)

/-- Run a computation on the first state coordinate and update the log with a note on the pre-state, the result and the old log. -/
def tap {σ L α : Type} {m : Type → Type} [Monad m] (work : StateT σ m α) (note : σ → α → L → L) : StateT (σ × L) m α :=
  fun s => (fun r => (r.1, (r.2, note s.1 r.1 s.2))) <$> work.run s.1

theorem tap_erase {σ L α : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (work : StateT σ m α)
    (note : σ → α → L → L) (s : σ × L) :
    Prod.map id Prod.fst <$> (tap work note).run s = work.run s.1 := by
  simp only [tap, StateT.run, Functor.map_map]
  exact id_map' _

/-- Build note: a published peer whose Build handle held a live token is logged with that token's reference and the hidden slot at the pre-take state (`WorldInterpreterBuild.service`). -/
def buildNote (session : Nat) (before : State n mlSource KemSK P)
    (reply : Option PqxdhServerRegistrationPublication.Response) (log : Log n) : Log n :=
  match (take session before).1, reply with
  | some ready, some response => ⟨.peer response.keyId, ready.reference, slotOf true before ready.reference⟩ :: log
  | _, _ => log

/-- Finish note: the ready query with a completed Beacon reference is logged with the owner handle, the reference and `readySlot (slotOf true) before ready` (`WorldInterpreterLeaves.finishHandler`). -/
def finishNote (index : Nat) (before : State n mlSource KemSK P)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource)).Domain)
    (log : Log n) : Log n :=
  match query with
  | .inr (_, _, .inr (.ok (some ready))) => ⟨.owner index, ready.reference, slotOf true before ready.reference⟩ :: log
  | _ => log

/-! ## Install anchoring -/

/-- The in-flight list of `after` extends that of `before` by prepending. -/
def Grows (before after : State n mlSource KemSK P) : Prop :=
  ∃ fresh : List Key, after.inFlight = fresh ++ before.inFlight

/-- An install entry is anchored at a state when its Key has been received there and its recorded slot is the hidden slot formula there. -/
def Anchored (e : State n mlSource KemSK P) (install : Install n) : Prop :=
  install.key ∈ e.inFlight ∧ install.slot = slotOf true e install.key

/-- Anchoring survives prepending to the in-flight list. -/
theorem anchored_grows (before after : State n mlSource KemSK P) (install : Install n)
    (grown : Grows before after) (anchored : Anchored before install) : Anchored after install := by
  obtain ⟨fresh, grown⟩ := grown
  refine ⟨grown ▸ List.mem_append_right _ anchored.1, ?_⟩
  rw [slotOf_grows before after install.key fresh grown anchored.1]
  exact anchored.2

/-- The Finish note at a ready query with a completed reference adds exactly the owner entry with the hidden install slot; it is anchored at the ready-query state as soon as the reference has been received there. -/
theorem finish_note_anchored (index : Nat) (before : State n mlSource KemSK P)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (log : Log n)
    (received : ready.reference ∈ before.inFlight) (install : Install n)
    (mem : install ∈ finishNote index before (.inr (owner, oneTime, .inr (.ok (some ready)))) log) :
    install ∈ log ∨ (install = ⟨.owner index, ready.reference, slotOf true before ready.reference⟩ ∧ Anchored before install) := by
  simp only [finishNote, List.mem_cons] at mem
  rcases mem with rfl | mem
  · exact Or.inr ⟨rfl, received, rfl⟩
  · exact Or.inl mem

section Family
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {E ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- The known Finish leaf handler (`finishHandler` at `slotOf false`) on the log-extended entry state, logging the ready query through `finishNote`. -/
noncomputable def ghostFinishHandler (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (Env n)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := mlSource))
      (StateT (State n mlSource KemSK P × Log n) (Env n)) := fun query =>
  tap (finishHandler (slotOf false) hmac old setup wire index packet query) fun before _ log => finishNote index before query log

/-- The known Finish callback (`finish` at `slotOf false`) under `ghostFinishHandler`. -/
noncomputable def ghostFinish (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (Env n)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    StateT (State n mlSource KemSK P × Log n) (Env n) (RustM (Option Pqxdh.Bytes)) :=
  simulateQ (ghostFinishHandler hmac old setup wire index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client

/-- The decorated known template service: `templateService` at `slotOf false` on the log-extended entry state; Build is logged through `buildNote`, Finish runs `ghostFinish`, every other query keeps the log. -/
noncomputable def ghostTemplate (selectedAccept : Nat) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource))
      (StateT (State n mlSource KemSK P × Log n) (Env n))
  | .inl (ordinal, .inl (.inr (.build session payload))) =>
      tap (templateService setup checks representation created selected pairs publicKey challenge writer credential view
        failure allocation reserveRegistration reservePeer erased helper (slotOf false) selectedAccept
        (.inl (ordinal, .inl (.inr (.build session payload)))))
        fun before reply log => buildNote session before reply log
  | .inl (ordinal, .inl (.inr (.finish owner raw))) => RegistrationNativeRawAdapter.resultOption <$>
      ghostFinish setup.hmac
        (agreementBeacon setup selected pairs publicKey challenge
          (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
            (.inl (ordinal, .inl (.inr (.finish owner raw))))))
        setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
        (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))
  | query => tap (templateService setup checks representation created selected pairs publicKey challenge writer credential view
        failure allocation reserveRegistration reservePeer erased helper (slotOf false) selectedAccept query)
        fun _ _ log => log


omit [AdapterSealPrimitive.Operations] in
theorem ghostFinish_erase (hmac : PqxdhSecretInputKdf.HmacSha512)
    (old : RegistrationNativeBeaconFrontend.Owner mlSource → PqxdhJointGapDh.ScalarBytes →
      QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old
        (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) (Env n)))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (s : State n mlSource KemSK P × Log n) :
    Prod.map id Prod.fst <$> (ghostFinish hmac old setup wire index packet).run s =
      (finish (slotOf false) hmac old setup wire index packet).run s.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (fun _ state => tap_erase _ _ state) _ s

/-- Erasure of the decorated template service: dropping the log gives the known template service on every query. -/
theorem ghostTemplate_erase (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (s : State n mlSource KemSK P × Log n) :
    Prod.map id Prod.fst <$> (ghostTemplate setup checks representation created selected pairs publicKey challenge writer
      credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept query).run s =
      (templateService setup checks representation created selected pairs publicKey challenge writer credential view
        failure allocation reserveRegistration reservePeer erased helper (slotOf false) selectedAccept query).run s.1 := by
  unfold ghostTemplate
  split
  · exact tap_erase _ _ s
  · rename_i ordinal owner raw
    change _ = (RegistrationNativeRawAdapter.resultOption <$> finish (slotOf false) setup.hmac
        (agreementBeacon setup selected pairs publicKey challenge
          (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := mlSource) selectedAccept
            (.inl (ordinal, .inl (.inr (.finish owner raw))))))
        setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) owner
        (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw))).run s.1
    rw [StateT.run_map, StateT.run_map, ← ghostFinish_erase, Functor.map_map, Functor.map_map]
    rfl
  · exact tap_erase _ _ s


/-- Build install anchoring: a supported decorated Build query prepends at most the taken reference to the in-flight list, and keeps every anchored log entry anchored while anchoring the entry it adds (the hidden slot at the pre-take state equals the formula after the take, `slotOf_install`). -/
theorem ghost_build_anchored (selectedAccept ordinal session : Nat) (payload)
    (s : State n mlSource KemSK P × Log n) (result)
    (supported : result ∈ support ((ghostTemplate setup checks representation created selected pairs publicKey challenge
      writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept
      (.inl (ordinal, .inl (.inr (.build session payload))))).run s))
    (prior : ∀ install ∈ s.2, Anchored s.1 install) :
    Grows s.1 result.2.1 ∧ ∀ install ∈ result.2.2, Anchored result.2.1 install := by
  simp only [ghostTemplate, tap, StateT.run, support_map] at supported
  obtain ⟨r, mem, rfl⟩ := supported
  have flight : r.2.inFlight = (take session s.1).2.inFlight := by
    change r ∈ support (((fun result => RegistrationNativeRawAdapter.responseOption
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacks.buildReply result)) <$>
      build (slotOf false) setup credential view failure allocation erased reservePeer helper writer setup.hmac session
        (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice))).run s.1) at mem
    rw [StateT.run_map, support_map] at mem
    obtain ⟨q, mem, rfl⟩ := mem
    simp only [StateT.run, build, support_map] at mem
    obtain ⟨w, -, rfl⟩ := mem
    rfl
  have taken : ∀ ready, (take session s.1).1 = some ready →
      (take session s.1).2.inFlight = ready.reference :: s.1.inFlight := by
    intro ready moved
    simp only [take] at moved ⊢
    rw [moved]
  have kept : (take session s.1).1 = none → (take session s.1).2.inFlight = s.1.inFlight := by
    intro moved
    simp only [take] at moved ⊢
    rw [moved]
  cases moved : (take session s.1).1 with
  | none =>
    have grown : Grows s.1 r.2 := ⟨[], by rw [flight, kept moved, List.nil_append]⟩
    refine ⟨grown, fun install mem => ?_⟩
    simp only [buildNote, moved] at mem
    exact anchored_grows _ _ _ grown (prior install mem)
  | some ready =>
    have same := flight.trans (taken ready moved)
    have grown : Grows s.1 r.2 := ⟨[ready.reference], by rw [same, List.singleton_append]⟩
    refine ⟨grown, fun install mem => ?_⟩
    cases reply : r.1 with
    | none =>
      simp only [buildNote, moved, reply] at mem
      exact anchored_grows _ _ _ grown (prior install mem)
    | some response =>
      simp only [buildNote, moved, reply, List.mem_cons] at mem
      rcases mem with rfl | mem
      · refine ⟨by rw [same]; exact List.mem_cons_self, ?_⟩
        exact (slotOf_install s.1 r.2 ready.reference [] (by rw [same, List.nil_append])).symm
      · exact anchored_grows _ _ _ grown (prior install mem)

end Family

/-! ## Decorated environment and client -/

section Step
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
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

/-- `zoom` on the log-extended environment state: the computation runs on the entry coordinate and the log. -/
def ghostZoom {α : Type} (work : StateT (State n mlSource KemSK P × Log n) (Env n) α) :
    StateT (EA n mlSource KemSK P × Log n) (Env n) α := fun s =>
  (fun result => (result.1, ({ s.1 with entry := result.2.1 }, result.2.2))) <$> work.run (s.1.entry, s.2)

/-- Mirror of `serviceA` at the known mode with `ghostTemplate`. -/
noncomputable def ghostServiceA (selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) (selectedAccept : Nat) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource))
      (StateT (EA n mlSource KemSK P × Log n) (Env n)) := fun query s =>
  ghostZoom (ghostTemplate setup checks representation s.1.created selected prepared.pairs prepared.publicKey prepared.challenge
    writer credential view failure allocation reserveRegistration reservePeer erased helper selectedAccept query) s

/-- Mirror of `annotatedA` with `ghostServiceA`; the archive capture acts on the environment coordinate. -/
noncomputable def ghostAnnotated (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (StateT (EA n mlSource KemSK P × Log n) (Env n)) :=
  fun query => do
    let before ← (·.1.entry) <$> get
    let reply ← ghostServiceA setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selected prepared selectedAccept (.inl (before.parsedAccepts, query))
    let after ← (·.1.entry) <$> get
    modify fun s => ({ s.1 with archive := s.1.archive ++ fields s.1.created (native zeroRoots before) ++
      (fields s.1.created (native zeroRoots after) ++ ephemeral (native zeroRoots after)) }, s.2)
    pure reply

/-- Mirror of `stepA` with `ghostAnnotated`. -/
noncomputable def ghostStep (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    QueryImpl RegistrationNativeEntropyInterface.EnvSpec
      (StateT (EA n mlSource KemSK P × Log n) (OracleComp (EnvEffects n))) := fun command =>
  simulateQ (ghostAnnotated setup checks representation writer credential view failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower (.inr command.val))

/-- Mirror of `envA` (with no startup, as `envOf`) with `ghostStep`. -/
noncomputable def ghostEnv (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    Environment n (EA n mlSource KemSK P × Log n) :=
  ⟨pure none, ghostStep setup checks representation writer credential view failure allocation reserveRegistration
    reservePeer erased helper selectedAccept selected prepared⟩


omit [AdapterSealPrimitive.Operations] in
theorem ghostZoom_erase {α : Type} (work : StateT (State n mlSource KemSK P × Log n) (Env n) α)
    (plain : StateT (State n mlSource KemSK P) (Env n) α)
    (erased : ∀ s, Prod.map id Prod.fst <$> work.run s = plain.run s.1) (s : EA n mlSource KemSK P × Log n) :
    Prod.map id Prod.fst <$> (ghostZoom work).run s = (zoom plain).run s.1 := by
  have step := erased (s.1.entry, s.2)
  simp only [ghostZoom, zoom, StateT.run] at step ⊢
  rw [← step, Functor.map_map, Functor.map_map]
  rfl

theorem ghostServiceA_erase (selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := mlSource)).Domain)
    (s : EA n mlSource KemSK P × Log n) :
    Prod.map id Prod.fst <$> (ghostServiceA setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selected prepared selectedAccept query).run s =
      (serviceA setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
        helper false selected prepared selectedAccept query).run s.1 :=
  ghostZoom_erase _ _ (fun state => ghostTemplate_erase setup checks representation s.1.created selected prepared.pairs
    prepared.publicKey prepared.challenge writer credential view failure allocation reserveRegistration reservePeer erased
    helper selectedAccept query state) s

theorem ghostAnnotated_erase (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (s : EA n mlSource KemSK P × Log n) :
    Prod.map id Prod.fst <$> (ghostAnnotated setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared query).run s =
      (annotatedA setup checks representation writer credential view failure allocation reserveRegistration reservePeer
        erased helper false selectedAccept selected prepared query).run s.1 := by
  simp only [ghostAnnotated, annotatedA, StateT.run_bind, StateT.run_map, StateT.run_get, StateT.run_modify,
    pure_bind, map_pure, bind_pure_comp]
  rw [← ghostServiceA_erase, Functor.map_map, Functor.map_map]
  rfl

/-- Erasure of the decorated environment step: dropping the log gives the known `stepA`. -/
theorem ghostStep_erase (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (command : RegistrationNativeEntropyInterface.EnvSpec.Domain) (s : EA n mlSource KemSK P × Log n) :
    Prod.map id Prod.fst <$> (ghostStep setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared command).run s =
      (stepA setup checks representation writer credential view failure allocation reserveRegistration reservePeer
        erased helper false selectedAccept selected prepared command).run s.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (fun query state => ghostAnnotated_erase setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared query state) _ s

end Step

/-- Mirror of `reserveA` on the log-extended state. -/
def ghostReserve {Failure : Type} (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure)) (amount : Nat) :
    StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure) := fun s =>
  (fun result => (result.1, (result.2, s.2))) <$>
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA reserveFrame amount).run s.1

/-- Mirror of `continuationA` on the log-extended state: the log is not read. -/
noncomputable def ghostContinuation {Value Out : Type}
    (second : RustM Value → RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out) :
    Value → EA n mlSource KemSK P × Log n → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out :=
  fun value s => RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.continuationA second value s.1

/-- Drop the install log from an outcome. -/
def eraseOutcome {E L Value : Type} : Outcome (E × L) Value → Outcome E Value :=
  Option.map fun result => (result.1, result.2.1, result.2.2.1)


/-! ## Gated program erasure -/

private theorem proj_bind {σ₁ σ₂ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (proj : σ₁ → σ₂)
    (x₁ : m (α × σ₁)) (x₂ : m (α × σ₂)) (f₁ : α → StateT σ₁ m β) (f₂ : α → StateT σ₂ m β)
    (hx : Prod.map id proj <$> x₁ = x₂) (hf : ∀ a s, Prod.map id proj <$> (f₁ a).run s = (f₂ a).run (proj s)) :
    Prod.map id proj <$> (x₁ >>= fun p => (f₁ p.1).run p.2) = x₂ >>= fun p => (f₂ p.1).run p.2 := by
  rw [← hx, map_bind, bind_map_left]
  exact bind_congr fun p => hf p.1 p.2

section Gated
variable {E₁ E₂ Failure : Type}

private theorem gate_erase {A : Type} (reserve₁ : Nat → StateT E₁ ProbComp (core.result.Result Unit Failure))
    (reserve₂ : Nat → StateT E₂ ProbComp (core.result.Result Unit Failure)) (proj : E₁ → E₂)
    (reserved : ∀ amount s, Prod.map id proj <$> (reserve₁ amount).run s = (reserve₂ amount).run (proj s))
    (size : A → Nat) (output : Option A) (s : E₁) :
    Prod.map id proj <$> (RegistrationNativePlatformOrdinaryGate.gate reserve₁ size output).run s =
      (RegistrationNativePlatformOrdinaryGate.gate reserve₂ size output).run (proj s) := by
  cases output with
  | none => simp [RegistrationNativePlatformOrdinaryGate.gate]
  | some value =>
    simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_bind]
    rw [← reserved, map_bind, bind_map_left]
    refine bind_congr fun p => ?_
    rcases p with ⟨result, state⟩
    cases result <;> simp

/-- The gated native environment interpreter commutes with a state projection under which the environment step and the reservation commute. -/
theorem gated_native_erase (env₁ : Environment n E₁) (env₂ : Environment n E₂)
    (reserve₁ : Nat → StateT E₁ ProbComp (core.result.Result Unit Failure))
    (reserve₂ : Nat → StateT E₂ ProbComp (core.result.Result Unit Failure)) (proj : E₁ → E₂)
    (stepped : ∀ command s, Prod.map id proj <$> (env₁.step command).run s = (env₂.step command).run (proj s))
    (reserved : ∀ amount s, Prod.map id proj <$> (reserve₁ amount).run s = (reserve₂ amount).run (proj s))
    (query : RegistrationNativeInterface.Spec.Domain) (s : E₁) :
    Prod.map id proj <$> (RegistrationNativePlatformGatedNativeEntropy.native env₁ reserve₁ query).run s =
      (RegistrationNativePlatformGatedNativeEntropy.native env₂ reserve₂ query).run (proj s) := by
  have world : ∀ s, Prod.map id proj <$> (RegistrationNativeEntropyWorld.native env₁ query).run s =
      (RegistrationNativeEntropyWorld.native env₂ query).run (proj s) := by
    intro s
    unfold RegistrationNativeEntropyWorld.native
    split
    all_goals first
      | (simp [RegistrationNativeEntropyWorld.environmentStep, StateT.run, StateT.lift]; done)
      | (simp only [RegistrationNativeEntropyWorld.environmentStep, StateT.run]
         rw [← simulateQ_map]
         congr 1
         first
           | exact stepped ⟨.create _ _ _, trivial⟩ s
           | exact stepped ⟨.bundle _, trivial⟩ s
           | exact stepped ⟨.accept _, trivial⟩ s
           | exact stepped ⟨.build _ _, trivial⟩ s
           | exact stepped ⟨.finish _ _, trivial⟩ s
           | exact stepped ⟨.hmac _ _, trivial⟩ s)
  have posted : ∀ (reply : RegistrationNativeInterface.Spec.Range query) s,
      Prod.map id proj <$> (RegistrationNativePlatformGatedNativeEntropy.post (n := n) reserve₁ query reply).run s =
        (RegistrationNativePlatformGatedNativeEntropy.post (n := n) reserve₂ query reply).run (proj s) := by
    intro reply s
    unfold RegistrationNativePlatformGatedNativeEntropy.post
    split
    · simp only [RegistrationNativePlatformGatedRecordInterface.closed, StateT.run]
      rw [← simulateQ_map]
      exact congrArg _ (gate_erase reserve₁ reserve₂ proj reserved _ _ s)
    · simp only [RegistrationNativePlatformGatedRecordInterface.closed, StateT.run]
      rw [← simulateQ_map]
      exact congrArg _ (gate_erase reserve₁ reserve₂ proj reserved _ _ s)
    · exact map_pure _ _
  exact proj_bind proj _ _ _ _ (world s) posted

/-- The post-extended gated World program commutes with a state projection under which the environment step, the reservation and the post continuation commute; the outcome's environment state is projected. -/
theorem gated_program_erase {Value Out Reader Response : Type} (env₁ : Environment n E₁) (env₂ : Environment n E₂)
    (reserve₁ : Nat → StateT E₁ ProbComp (core.result.Result Unit Failure))
    (reserve₂ : Nat → StateT E₂ ProbComp (core.result.Result Unit Failure)) (proj : E₁ → E₂)
    (stepped : ∀ command s, Prod.map id proj <$> (env₁.step command).run s = (env₂.step command).run (proj s))
    (reserved : ∀ amount s, Prod.map id proj <$> (reserve₁ amount).run s = (reserve₂ amount).run (proj s))
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (initial : E₁)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation₁ : Value → E₁ → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (continuation₂ : Value → E₂ → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (continued : ∀ value s, continuation₁ value s = continuation₂ value (proj s)) :
    Option.map (fun result => (result.1, result.2.1, proj result.2.2)) <$>
        RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program env₁ reserve₁ crypto codec serverKid bounds
          work created initial hmac continuation₁ =
      RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program env₂ reserve₂ crypto codec serverKid bounds
        work created (proj initial) hmac continuation₂ := by
  have inner := map_run_simulateQ_eq_of_query_map_eq
    (RegistrationNativePlatformGatedNativeEntropy.native env₁ reserve₁)
    (RegistrationNativePlatformGatedNativeEntropy.native env₂ reserve₂) proj
    (gated_native_erase env₁ env₂ reserve₁ reserve₂ proj stepped reserved)
    (RegistrationNativeLedger.wrap crypto codec serverKid bounds
      (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P work)) initial
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program,
    RegistrationNativePlatformGatedNativeEntropy.program, ← inner, map_bind, bind_map_left]
  refine bind_congr fun result => ?_
  rcases result with ⟨⟨value, ledger⟩, state⟩
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep, continued, Functor.map_map]
  rfl

end Gated

/-! ## Decorated known World client -/

section Clients
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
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

/-- Mirror of `envOf` with `ghostEnv`. -/
noncomputable def ghostEnvOf (initial : RegistrationNativeExperiment.Initial n KemSK source) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :
    Environment n (EA n source KemSK P × Log n) :=
  ghostEnv setup checks configuration.agreement.representation
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
    configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) selectedAccept selected prepared

/-- The decorated known World client (decision D10): `workWith false` on the environment state extended by the install log, starting from the empty log. Its replies and environment transitions are those of `knownWork` (`ghost_erase`). -/
noncomputable def ghostWork (target : Fin budget.accept × Fin budget.capacity) :
    OracleComp (WorldSpec n) (Outcome (EA n source KemSK P × Log n) (Value × Out)) := do
  let started ← startW (n := n) (KemSK := KemSK) setup source ensureInit identityIndex serverKeyId
  match started with
  | none => pure none
  | some initial =>
    let prepared ← simulateQ coinLift (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
    RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program
      (ghostEnvOf configuration initial target.1.val target.2.val prepared)
      (ghostReserve configuration.reserveFrame)
      setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds
      (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public))
      initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, []) setup.hmac
      (ghostContinuation (second initial.public))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Ghost erasure (D10): dropping the install log from the decorated client's outcome gives exactly the known World client `knownWork`, the client of `RegistrationNativeRecordViewCrypto.real setup codec route (knownWork …)`. -/
theorem ghost_erase (target : Fin budget.accept × Fin budget.capacity) :
    eraseOutcome <$> ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId target =
      knownWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit identityIndex
        serverKeyId target := by
  rw [knownWork_unfold, workWith_unfold]
  unfold ghostWork
  rw [map_bind]
  refine bind_congr fun started => ?_
  cases started with
  | none => exact map_pure _ _
  | some initial =>
    rw [map_bind]
    refine bind_congr fun prepared => ?_
    exact gated_program_erase _ _ _ _ Prod.fst
      (fun command state => ghostStep_erase setup checks configuration.agreement.representation
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential
        configuration.keyView configuration.sealFailure
        (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
        configuration.reserveRegistration configuration.reservePeer configuration.erased
        (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
        command state)
      (fun amount state => by
        simp only [ghostReserve, StateT.run, Functor.map_map]
        exact id_map' _)
      _ _ _ _ _ _ _ _ _ _ (fun _ _ => rfl)

end Clients

/-! ## Ghost slot map and record view -/

/-- The ghost slot map (decisions D2/D3/D10): a handle's slot is the hidden slot formula `slotOf true` on the final entry state at the Key most recently logged for that handle; unlogged handles have no slot. -/
def ghostSlots (a : EA n mlSource KemSK P) (log : Log n) (handle : PqxdhDeploymentInterface.Handle) : Option (Slot n) :=
  match log.find? (fun install => decide (install.handle = handle)) with
  | some install => slotOf true a.entry install.key
  | none => none

/-- The ghost record view: the record view of a decorated run with the install log dropped from its result and its slot map replaced by `ghostSlots` of the final environment state and log (empty when the run has no outcome). -/
def ghostView {Value : Type}
    (view : RegistrationNativeRecordPackage.View n (EA n mlSource KemSK P × Log n) Value) :
    RegistrationNativeRecordPackage.View n (EA n mlSource KemSK P) Value :=
  ⟨eraseOutcome view.result, view.produced, view.raw,
    match view.result with
    | some (_, _, final, log) => ghostSlots final log
    | none => fun _ => none⟩

/-- The ghost record-view distribution of a decorated World client: the real record view (`RegistrationNativeRecordViewCrypto.real`) of the decorated run, read through `ghostView`. known_world's right-hand side is `recordObserver … <$> ghostReal setup codec route (ghostWork … t)`, and A-FA-19 compares it with the hidden run. -/
noncomputable def ghostReal {ι Reader Response Value : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) (Outcome (EA n mlSource KemSK P × Log n) Value)) :
    ProbComp (RegistrationNativeRecordPackage.View n (EA n mlSource KemSK P) Value) :=
  ghostView <$> RegistrationNativeRecordViewCrypto.real setup codec route work


/-- On an anchored log the ghost slot of a handle at the final state is the slot recorded at its latest install. -/
theorem ghostSlots_anchored (a : EA n mlSource KemSK P) (log : Log n) (handle : PqxdhDeploymentInterface.Handle)
    (anchored : ∀ install ∈ log, Anchored a.entry install) :
    ghostSlots a log handle = (log.find? (fun install => decide (install.handle = handle))).bind Install.slot := by
  unfold ghostSlots
  cases found : log.find? (fun install => decide (install.handle = handle)) with
  | none => rfl
  | some install => exact (anchored install (List.mem_of_find?_eq_some found)).2.symm


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.idx_eraseDups_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.idx_eraseDups_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.idx_eraseDups_append_cons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.idx_eraseDups_append_cons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atomMessages_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atomMessages_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slotOf_grows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slotOf_grows

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slotOf_install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.slotOf_install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Install' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Log' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Log

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tap' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tap_erase' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.tap_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.buildNote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.buildNote

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishNote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finishNote

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Grows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Grows

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Anchored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.Anchored

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.anchored_grows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.anchored_grows

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_note_anchored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.finish_note_anchored

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostFinishHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostFinishHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostFinish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostTemplate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostTemplate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostFinish_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostFinish_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostTemplate_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostTemplate_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_build_anchored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_build_anchored

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostZoom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostZoom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostServiceA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostServiceA

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostAnnotated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostAnnotated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostEnv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostEnv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostZoom_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostZoom_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostServiceA_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostServiceA_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostAnnotated_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostAnnotated_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostStep_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostStep_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostReserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostReserve

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostContinuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostContinuation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.eraseOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.eraseOutcome

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.gated_native_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.gated_native_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.gated_program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.gated_program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostEnvOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostEnvOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostSlots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostSlots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostReal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostSlots_anchored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostSlots_anchored
