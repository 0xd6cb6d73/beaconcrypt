-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeFront
import BeaconcryptCore.Computational.RegistrationNativePublicObservation
/-! The token part of the Bridge run invariant (A-FA-17 step V3, clauses 1 and 2 with R1/R2).

`TokenInv` relates the native transcript, the entry state and the install log of the decorated known client:
- the parsed-Accept counter is the number of Accept entries whose raw Init parses on the canonical concrete wire (`parsed`);
- the provider phase is set only after the selected parsed Accept (`phase`);
- every successful Accept or Build handle is below the store length (`handles`, `builds`);
- every live token stored at the handle of an Accept entry satisfies `AccGood` for the parsed ordinal of that entry (`tokens`): it comes from an authenticated parse of the raw Init, and if the ordinal is the selected one and the authenticated PQ key is the challenge key, its reference word is the atom and its ciphertext the challenge;
- every logged peer install has a Build entry with its key ID whose session's Accept entries satisfy `AccGood` for the install key (`peers`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativeEntropyRun (Outcome)

/-! ## Transcript counting -/

/-- The canonical concrete wire of the ledger codec. -/
noncomputable abbrev canonWire : RegistrationNativeWire.Wire :=
  RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

/-- The number of Accept entries whose raw Init parses on the canonical concrete wire (the ordinal counter of `firstAccept`). -/
noncomputable def parsedCount (transcript : List RegistrationNativeInterface.Entry) : Nat :=
  (transcript.map RegistrationNativeLedgerHiding.view).countP (RegistrationNativePublicObservation.parsedPublic canonWire)

theorem parsedPublic_entry (entry : RegistrationNativeInterface.Entry) :
    RegistrationNativePublicObservation.parsedPublic canonWire (RegistrationNativeLedgerHiding.view entry) =
      match entry.query with
      | .inl (.inr (.accept raw)) => (RegistrationNativeWire.readInit canonWire raw).isSome
      | _ => false := by
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · rfl
  · cases command <;> rfl
  · rfl

theorem parsedCount_append (transcript : List RegistrationNativeInterface.Entry) (entry : RegistrationNativeInterface.Entry) :
    parsedCount (transcript ++ [entry]) = parsedCount transcript +
      (if RegistrationNativePublicObservation.parsedPublic canonWire (RegistrationNativeLedgerHiding.view entry) then 1 else 0) := by
  simp only [parsedCount, List.map_append, List.map_cons, List.map_nil, List.countP_append, List.countP_cons,
    List.countP_nil, Nat.zero_add]

/-- A non-Accept entry does not change the counter. -/
theorem parsedCount_other (transcript : List RegistrationNativeInterface.Entry) (entry : RegistrationNativeInterface.Entry)
    (notAccept : ∀ raw, entry.query ≠ .inl (.inr (.accept raw))) :
    parsedCount (transcript ++ [entry]) = parsedCount transcript := by
  rw [parsedCount_append, parsedPublic_entry]
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · rfl
  · cases command
    case accept raw => exact absurd rfl (notAccept raw)
    all_goals rfl
  · rfl

theorem take_append_old {α : Type} (transcript : List α) (entry : α) (index : Nat) (below : index ≤ transcript.length) :
    (transcript ++ [entry]).take index = transcript.take index :=
  List.take_append_of_le_length below

theorem getElem?_append_cases {α : Type} (transcript : List α) (entry entry' : α) (index : Nat)
    (found : (transcript ++ [entry])[index]? = some entry') :
    (index < transcript.length ∧ transcript[index]? = some entry') ∨ (index = transcript.length ∧ entry' = entry) := by
  by_cases below : index < transcript.length
  · left
    refine ⟨below, ?_⟩
    rw [List.getElem?_append_left below] at found
    exact found
  · right
    rw [List.getElem?_append_right (Nat.le_of_not_lt below)] at found
    have bound := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_singleton] at bound
    have same : index = transcript.length := by omega
    subst same
    simp only [Nat.sub_self, List.getElem?_singleton, ite_true, Option.some.injEq] at found
    exact ⟨rfl, found.symm⟩

theorem entry_accept_query (query : RegistrationNativeInterface.Spec.Domain)
    (reply : RegistrationNativeInterface.FullSpec.Range (.inl query)) (raw : Pqxdh.Bytes) (session : Nat)
    (same : (⟨.inl query, reply⟩ : RegistrationNativeInterface.Entry) = ⟨.inl (.inr (.accept raw)), some session⟩) :
    query = .inr (.accept raw) := by
  cases same
  rfl

/-! ## Store facts -/

theorem take_found (handle : Nat)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (moved : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).1 = some ready) :
    before.sessions[handle]? = some (some ready) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take at moved
  split at moved
  · cases moved
  · cases moved
  · rename_i ready' found
    cases moved
    exact found

theorem take_length (handle : Nat) (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).2.sessions.length =
      before.sessions.length := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take
  split <;> simp

theorem take_live (handle : Nat) (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (session : Nat) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (live : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).2.sessions[session]? =
      some (some ready)) : before.sessions[session]? = some (some ready) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take at live
  split at live
  · exact live
  · exact live
  · rename_i ready' found
    change (before.sessions.set handle none)[session]? = some (some ready) at live
    by_cases same : session = handle
    · subst same
      simp only [List.getElem?_set_self', found] at live
      cases live
    · rw [List.getElem?_set_ne (fun equal => same equal.symm)] at live
      exact live

/-! ## The invariant -/

section Inv
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- The Accept fact of a stored or installed key: the raw Init parses to an authenticated packet, and at the selected ordinal with the challenge PQ key the key is atom and the ciphertext is the challenge. -/
def AccGood (selectedAccept : Nat) (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (count : Nat) (raw : Pqxdh.Bytes) (key : Key) (ciphertext : Std.Array Std.U8 1088#usize) : Prop :=
  ∃ packet, RegistrationNativeWire.readInit canonWire raw = some packet ∧ ∃ authenticated,
    Authenticates (n := n) crypto verify packet authenticated ∧
    (count = selectedAccept → RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key = publicKey →
      key.word = .atom ∧ ciphertext = PqxdhAcceptedRegistration.ciphertextArray challenge)

/-- A successful Accept entry at a position of the transcript. -/
def AcceptEntry (transcript : List RegistrationNativeInterface.Entry) (index : Nat) (raw : Pqxdh.Bytes) (session : Nat) : Prop :=
  transcript[index]? = some ⟨.inl (.inr (.accept raw)), some session⟩

/-- Token part of the Bridge run invariant. -/
structure TokenInv (selectedAccept : Nat) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (transcript : List RegistrationNativeInterface.Entry)
    (e : State n mlSource KemSK P) (log : Log n) : Prop where
  parsed : e.parsedAccepts = parsedCount transcript
  phase : e.provider.2.isSome = true → selectedAccept < e.parsedAccepts
  handles : ∀ index raw session, AcceptEntry transcript index raw session → session < e.front.sessions.length
  builds : ∀ session payload response, BuildEntry transcript session payload response → session < e.front.sessions.length
  tokens : ∀ index raw session, AcceptEntry transcript index raw session → ∀ ready, e.front.sessions[session]? = some (some ready) →
    AccGood (n := n) selectedAccept publicKey challenge crypto verify (parsedCount (transcript.take index)) raw ready.reference
      ready.agreement.pending.kem_ciphertext
  peers : ∀ install ∈ log, ∀ keyId, install.handle = .peer keyId → ∃ session payload response,
    BuildEntry transcript session payload response ∧ response.keyId = keyId ∧ ∀ index raw, AcceptEntry transcript index raw session →
      ∃ ciphertext, AccGood (n := n) selectedAccept publicKey challenge crypto verify (parsedCount (transcript.take index)) raw install.key ciphertext

theorem acceptEntry_append (transcript : List RegistrationNativeInterface.Entry) (entry : RegistrationNativeInterface.Entry)
    (index : Nat) (raw : Pqxdh.Bytes) (session : Nat) (found : AcceptEntry (transcript ++ [entry]) index raw session) :
    (index < transcript.length ∧ AcceptEntry transcript index raw session) ∨
      (index = transcript.length ∧ entry = ⟨.inl (.inr (.accept raw)), some session⟩) := by
  rcases getElem?_append_cases transcript entry _ index found with old | ⟨last, same⟩
  · exact .inl old
  · exact .inr ⟨last, same.symm⟩

theorem acceptEntry_old (transcript : List RegistrationNativeInterface.Entry) (entry : RegistrationNativeInterface.Entry)
    (index : Nat) (raw : Pqxdh.Bytes) (session : Nat) (old : AcceptEntry transcript index raw session) :
    AcceptEntry (transcript ++ [entry]) index raw session := by
  unfold AcceptEntry at old ⊢
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1]
  exact old

theorem acceptEntry_take (transcript : List RegistrationNativeInterface.Entry) (entry : RegistrationNativeInterface.Entry)
    (index : Nat) (raw : Pqxdh.Bytes) (session : Nat) (old : AcceptEntry transcript index raw session) :
    (transcript ++ [entry]).take index = transcript.take index :=
  take_append_old transcript entry index (Nat.le_of_lt (List.getElem?_eq_some_iff.mp old).1)

theorem token_start (selectedAccept : Nat) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (e : State n mlSource KemSK P) (parsed : e.parsedAccepts = 0)
    (unset : e.provider.2 = none) :
    TokenInv selectedAccept publicKey challenge crypto verify [] e ([] : Log n) := by
  refine ⟨(by rw [parsed]; rfl), (fun set => by rw [unset] at set; cases set), fun index raw session found => ?_,
    fun session payload response found => ?_, fun index raw session found => ?_, fun install mem => by cases mem⟩
  · simp [AcceptEntry] at found
  · simp [BuildEntry] at found
  · simp [AcceptEntry] at found

/-- Appending an entry that is neither an Accept nor a Build keeps the invariant if the frame holds and the log only grows by owner installs. -/
theorem token_frame (selectedAccept : Nat) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (transcript : List RegistrationNativeInterface.Entry)
    (entry : RegistrationNativeInterface.Entry) (e e' : State n mlSource KemSK P) (log log' : Log n)
    (held : TokenInv selectedAccept publicKey challenge crypto verify transcript e log)
    (counted : parsedCount (transcript ++ [entry]) = parsedCount transcript)
    (noAccept : ∀ raw session, entry ≠ ⟨.inl (.inr (.accept raw)), some session⟩)
    (notBuild : ∀ session payload response, entry ≠ ⟨.inl (.inr (.build session payload)), some response⟩)
    (kept : SessKeep e e') (grown : Grow log log') :
    TokenInv selectedAccept publicKey challenge crypto verify (transcript ++ [entry]) e' log' := by
  have oldAccept : ∀ index raw session, AcceptEntry (transcript ++ [entry]) index raw session →
      AcceptEntry transcript index raw session ∧ index < transcript.length := by
    intro index raw session found
    rcases acceptEntry_append transcript entry index raw session found with ⟨below, old⟩ | ⟨-, same⟩
    · exact ⟨old, below⟩
    · exact absurd same (noAccept raw session)
  have oldBuild : ∀ session payload response, BuildEntry (transcript ++ [entry]) session payload response →
      BuildEntry transcript session payload response := by
    intro session payload response found
    rcases (buildEntry_append transcript entry session payload response).mp found with old | same
    · exact old
    · exact absurd same (notBuild session payload response)
  obtain ⟨sessions, parsed, provider⟩ := kept
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [parsed, counted]
    exact held.parsed
  · intro set
    rw [parsed]
    exact held.phase (by rw [← provider]; exact set)
  · intro index raw session found
    rw [sessions]
    exact held.handles index raw session (oldAccept index raw session found).1
  · intro session payload response found
    rw [sessions]
    exact held.builds session payload response (oldBuild session payload response found)
  · intro index raw session found ready live
    obtain ⟨old, below⟩ := oldAccept index raw session found
    rw [take_append_old transcript entry index (Nat.le_of_lt below)]
    exact held.tokens index raw session old ready (by rw [← sessions]; exact live)
  · intro install mem keyId peer
    have older : install ∈ log := by
      rcases grown.2 install mem with old | ⟨owner, owner_eq⟩
      · exact old
      · rw [peer] at owner_eq
        cases owner_eq
    obtain ⟨session, payload, response, entryMem, key, good⟩ := held.peers install older keyId peer
    refine ⟨session, payload, response, (buildEntry_append _ _ _ _ _).mpr (.inl entryMem), key, fun index raw found => ?_⟩
    obtain ⟨old, below⟩ := oldAccept index raw session found
    rw [take_append_old transcript entry index (Nat.le_of_lt below)]
    exact good index raw old

theorem token_secret (selectedAccept : Nat) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (transcript : List RegistrationNativeInterface.Entry)
    (e : State n mlSource KemSK P) (log : Log n) (secrecy : PqxdhDeploymentInterface.Secrecy)
    (reply : RegistrationNativeInterface.FullSpec.Range (.inr secrecy))
    (held : TokenInv selectedAccept publicKey challenge crypto verify transcript e log) :
    TokenInv selectedAccept publicKey challenge crypto verify (transcript ++ [⟨.inr secrecy, reply⟩]) e log :=
  token_frame selectedAccept publicKey challenge crypto verify transcript _ e e log log held
    (parsedCount_other transcript _ (fun _ same => by cases same)) (fun _ _ same => by cases same)
    (fun _ _ _ same => by cases same) (sessKeep_refl e) (grow_refl log)

end Inv

/-! ## Preservation by native queries -/

section Step
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
variable {E ι P KemSK : Type} {mlSource : RegistrationNativeMldsa.Source} {base : OracleSpec ι} {n : Nat}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- A native Accept query keeps the token invariant. -/
theorem token_accept {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserve : Nat → StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp)) (raw : Pqxdh.Bytes)
    (transcript : List RegistrationNativeInterface.Entry) (x : (EA n mlSource KemSK P × Log n) × W)
    (held : TokenInv selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify transcript x.1.1.entry x.1.2) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) reserve world
      (.inr (.accept raw))).run x)) :
    TokenInv selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify
      (transcript ++ [⟨.inl (.inr (.accept raw)), y.1⟩]) y.2.1.1.entry y.2.1.2 := by
  obtain ⟨logSame, result⟩ := native_accept setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared reserve world raw x y hy
  rw [logSame]
  rcases result with ⟨refused, reply, entrySame⟩ | ⟨packet, found, post⟩
  · rw [entrySame]
    refine token_frame selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify transcript _ _ _ _ _ held ?_
      (fun raw' session same => ?_) (fun _ _ _ same => by cases same) (sessKeep_refl _) (grow_refl _)
    · rw [parsedCount_append, parsedPublic_entry]
      simp only [refused, Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_zero]
    · simp only [RegistrationNativeInterface.Entry.mk.injEq] at same
      rw [reply] at same
      exact absurd same.2 (by simp)
  · have grown : (∀ (session : Nat) (r : Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Server),
        x.1.1.entry.front.sessions[session]? = some r → y.2.1.1.entry.front.sessions[session]? = some r) ∧
        x.1.1.entry.front.sessions.length ≤ y.2.1.1.entry.front.sessions.length := by
      cases reply : y.1 with
      | none =>
        have kept := post.kept (fun handle same => by simp only at same; rw [reply] at same; cases same)
        exact ⟨fun session r live => by rw [kept]; exact live, by rw [kept]⟩
      | some handle =>
        obtain ⟨-, ready, appended, -⟩ := post.appended handle (by simp only; rw [reply])
        refine ⟨fun session r live => ?_, by rw [appended]; simp⟩
        rw [appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp live).1]
        exact live
    have newEntry : ∀ raw' session, (⟨.inl (.inr (.accept raw)), y.1⟩ : RegistrationNativeInterface.Entry) =
        ⟨.inl (.inr (.accept raw')), some session⟩ →
        raw' = raw ∧ session = x.1.1.entry.front.sessions.length ∧ ∃ ready,
          y.2.1.1.entry.front.sessions = x.1.1.entry.front.sessions ++ [some ready] ∧
          TokFact (decide (x.1.1.entry.parsedAccepts = selectedAccept)) prepared.publicKey prepared.challenge
            setup.source.crypto mlSource.verify packet
            x.1.1.entry ready := by
      intro raw' session same
      simp only [RegistrationNativeInterface.Entry.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
        RegistrationNativeInterface.Command.accept.injEq] at same
      obtain ⟨rfl, replied⟩ := same
      have replied' : y.1 = some session := eq_of_heq replied
      obtain ⟨length, ready, appended, fact⟩ := post.appended session (by simp only; rw [replied'])
      exact ⟨rfl, length, ready, appended, fact⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [post.parsed, held.parsed, parsedCount_append, parsedPublic_entry]
      simp only [found, Option.isSome_some, ite_true]
    · intro set
      rw [post.parsed]
      cases unset : x.1.1.entry.provider.2 with
      | some ciphertext =>
        have before := held.phase (by rw [unset]; rfl)
        omega
      | none =>
        cases exposed : decide (x.1.1.entry.parsedAccepts = selectedAccept) with
        | false =>
          have cleared := post.provider unset exposed
          rw [cleared] at set
          cases set
        | true =>
          have same := of_decide_eq_true exposed
          omega
    · intro index raw' session found'
      rcases acceptEntry_append transcript _ index raw' session found' with ⟨-, old⟩ | ⟨-, same⟩
      · exact lt_of_lt_of_le (held.handles index raw' session old) grown.2
      · obtain ⟨-, length, ready, appended, -⟩ := newEntry raw' session same
        rw [appended, length]
        simp
    · intro session payload response found'
      rcases (buildEntry_append _ _ _ _ _).mp found' with old | same
      · exact lt_of_lt_of_le (held.builds session payload response old) grown.2
      · cases same
    · intro index raw' session found' ready live
      rcases acceptEntry_append transcript _ index raw' session found' with ⟨below, old⟩ | ⟨last, same⟩
      · rw [take_append_old transcript _ index (Nat.le_of_lt below)]
        have bound := held.handles index raw' session old
        have previous : x.1.1.entry.front.sessions[session]? = some (some ready) := by
          obtain ⟨r, found''⟩ : ∃ r, x.1.1.entry.front.sessions[session]? = some r :=
            ⟨_, List.getElem?_eq_getElem bound⟩
          rw [grown.1 session r found''] at live
          rw [found'', live]
        exact held.tokens index raw' session old ready previous
      · obtain ⟨rfl, length, stored, appended, authenticated, auth, atomic⟩ := newEntry raw' session same
        rw [last, take_append_old transcript _ transcript.length (Nat.le_refl _), List.take_length]
        have sameReady : ready = stored := by
          rw [appended, length, List.getElem?_append_right (Nat.le_refl _)] at live
          simp only [Nat.sub_self, List.getElem?_singleton, ite_true, Option.some.injEq] at live
          exact live.symm
        subst sameReady
        refine ⟨packet, found, authenticated, auth, fun count matching => ?_⟩
        have ordinal : x.1.1.entry.parsedAccepts = selectedAccept := held.parsed.trans count
        have unset : x.1.1.entry.provider.2 = none := by
          cases phase : x.1.1.entry.provider.2 with
          | none => rfl
          | some ciphertext =>
            have before := held.phase (by rw [phase]; rfl)
            omega
        exact atomic (decide_eq_true ordinal) unset matching
    · intro install mem keyId peer
      obtain ⟨session, payload, response, entryMem, key, good⟩ := held.peers install mem keyId peer
      refine ⟨session, payload, response, (buildEntry_append _ _ _ _ _).mpr (.inl entryMem), key, fun index raw' found' => ?_⟩
      rcases acceptEntry_append transcript _ index raw' session found' with ⟨below, old⟩ | ⟨-, same⟩
      · rw [take_append_old transcript _ index (Nat.le_of_lt below)]
        exact good index raw' old
      · obtain ⟨-, length, -⟩ := newEntry raw' session same
        have bound := held.builds session payload response entryMem
        omega

/-- A native Build query keeps the token invariant. -/
theorem token_build {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserve : Nat → StateT (EA n mlSource KemSK P × Log n) ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp)) (session : Nat)
    (payload : Option Pqxdh.Bytes) (transcript : List RegistrationNativeInterface.Entry)
    (x : (EA n mlSource KemSK P × Log n) × W)
    (held : TokenInv selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify transcript x.1.1.entry x.1.2) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) reserve world
      (.inr (.build session payload))).run x)) :
    TokenInv selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify
      (transcript ++ [⟨.inl (.inr (.build session payload)), y.1⟩]) y.2.1.1.entry y.2.1.2 := by
  obtain ⟨logged, taken⟩ := native_build_log setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared reserve world session payload x y hy
  obtain ⟨parsedSame, providerSame, sessionsCase⟩ := native_build_front setup checks representation writer credential view
    failure allocation reserveRegistration reservePeer erased helper selectedAccept selected prepared reserve world session
    payload x y hy
  have length : y.2.1.1.entry.front.sessions.length = x.1.1.entry.front.sessions.length := by
    rcases sessionsCase with same | same <;> rw [same]
    exact take_length _ _
  have live : ∀ (session' : Nat) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server),
      y.2.1.1.entry.front.sessions[session']? = some (some ready) → x.1.1.entry.front.sessions[session']? = some (some ready) := by
    intro session' ready found
    rcases sessionsCase with same | same <;> rw [same] at found
    · exact found
    · exact take_live _ _ _ _ found
  have oldAccept : ∀ index raw session', AcceptEntry (transcript ++ [⟨.inl (.inr (.build session payload)), y.1⟩]) index raw
      session' → AcceptEntry transcript index raw session' ∧ index < transcript.length := by
    intro index raw session' found
    rcases acceptEntry_append transcript _ index raw session' found with ⟨below, old⟩ | ⟨-, same⟩
    · exact ⟨old, below⟩
    · cases same
  have oldPeer : ∀ install ∈ x.1.2, ∀ keyId, install.handle = .peer keyId → ∃ session' payload' response',
      BuildEntry (transcript ++ [⟨.inl (.inr (.build session payload)), y.1⟩]) session' payload' response' ∧
        response'.keyId = keyId ∧ ∀ index raw, AcceptEntry (transcript ++ [⟨.inl (.inr (.build session payload)), y.1⟩]) index
          raw session' → ∃ ciphertext, AccGood (n := n) selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify
            (parsedCount (List.take index (transcript ++
              [(⟨.inl (.inr (.build session payload)), y.1⟩ : RegistrationNativeInterface.Entry)]))) raw install.key ciphertext := by
    intro install mem keyId peer
    obtain ⟨session', payload', response', entryMem, key, good⟩ := held.peers install mem keyId peer
    refine ⟨session', payload', response', (buildEntry_append _ _ _ _ _).mpr (.inl entryMem), key, fun index raw found => ?_⟩
    obtain ⟨old, below⟩ := oldAccept index raw session' found
    rw [take_append_old transcript _ index (Nat.le_of_lt below)]
    exact good index raw old
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [parsedSame, parsedCount_other transcript _ (fun _ same => by cases same)]
    exact held.parsed
  · intro set
    rw [parsedSame]
    exact held.phase (by rw [← providerSame]; exact set)
  · intro index raw session' found
    rw [length]
    exact held.handles index raw session' (oldAccept index raw session' found).1
  · intro session' payload' response' found
    rw [length]
    rcases (buildEntry_append _ _ _ _ _).mp found with old | same
    · exact held.builds session' payload' response' old
    · simp only [RegistrationNativeInterface.Entry.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
        RegistrationNativeInterface.Command.build.injEq] at same
      obtain ⟨⟨rfl, rfl⟩, replied⟩ := same
      obtain ⟨ready, moved⟩ := taken response' (eq_of_heq replied)
      exact (List.getElem?_eq_some_iff.mp (take_found _ _ _ moved)).1
  · intro index raw session' found ready stored
    obtain ⟨old, below⟩ := oldAccept index raw session' found
    rw [take_append_old transcript _ index (Nat.le_of_lt below)]
    exact held.tokens index raw session' old ready (live session' ready stored)
  · revert logged taken oldPeer
    rcases y with ⟨reply, state, w'⟩
    intro logged taken oldPeer
    change Option PqxdhServerRegistrationPublication.Response at reply
    cases reply with
    | none =>
      change state.2 = buildNote session x.1.1.entry none x.1.2 at logged
      rw [buildNote_none] at logged
      rw [logged]
      exact oldPeer
    | some response =>
      obtain ⟨ready, readyEq⟩ := taken response rfl
      have logEq : state.2 = ⟨.peer response.keyId, ready.reference,
          RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true x.1.1.entry ready.reference⟩ ::
            x.1.2 := by
        change state.2 = buildNote session x.1.1.entry (some response) x.1.2 at logged
        rw [logged]
        simp only [buildNote, readyEq]
      intro install mem keyId peer
      change install ∈ state.2 at mem
      rw [logEq] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · cases peer
        refine ⟨session, payload, response, (buildEntry_append _ _ _ _ _).mpr (.inr rfl), rfl, fun index raw found => ?_⟩
        obtain ⟨old, below⟩ := oldAccept index raw session found
        rw [take_append_old transcript _ index (Nat.le_of_lt below)]
        exact ⟨_, held.tokens index raw session old ready (take_found _ _ _ readyEq)⟩
      · exact oldPeer install mem keyId peer

/-- Every native query of the decorated environment, recorded in the transcript, keeps the token invariant (any World). -/
theorem token_core {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp))
    (query : RegistrationNativeInterface.Spec.Domain) (transcript : List RegistrationNativeInterface.Entry)
    (e : EA n mlSource KemSK P × Log n) (w : W)
    (held : TokenInv selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify transcript e.1.entry e.2) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame) world
      query).run (e, w))) :
    TokenInv selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify (transcript ++ [⟨.inl query, y.1⟩]) y.2.1.1.entry y.2.1.2 := by
  by_cases isAccept : ∃ raw, query = .inr (.accept raw)
  · obtain ⟨raw, rfl⟩ := isAccept
    exact token_accept setup checks representation writer credential view failure allocation reserveRegistration reservePeer
      erased helper selectedAccept selected prepared _ world raw transcript (e, w) held y hy
  by_cases isBuild : ∃ session payload, query = .inr (.build session payload)
  · obtain ⟨session, payload, rfl⟩ := isBuild
    exact token_build setup checks representation writer credential view failure allocation reserveRegistration reservePeer
      erased helper selectedAccept selected prepared _ world session payload transcript (e, w) held y hy
  have notAccept : ∀ raw, query ≠ .inr (.accept raw) := fun raw same => isAccept ⟨raw, same⟩
  have notBuild : ∀ session payload, query ≠ .inr (.build session payload) :=
    fun session payload same => isBuild ⟨session, payload, same⟩
  refine token_frame selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify transcript _ _ _ _ _ held
    (parsedCount_other transcript _ (fun raw same => notAccept raw (by cases same; rfl)))
    (fun raw session same => notAccept raw (entry_accept_query query y.1 raw session same))
    (fun session payload response same => notBuild session payload (entry_build_query query y.1 session payload response same))
    (native_keep setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper selectedAccept selected prepared reserveFrame world query notAccept notBuild (e, w) y hy)
    (native_log_grow setup checks representation writer credential view failure allocation reserveRegistration reservePeer
      erased helper selectedAccept selected prepared reserveFrame world query notBuild (e, w) y hy)

/-- A coin or send query of the secrecy callbacks (no transcript entry) keeps the token invariant. -/
theorem token_quiet {Failure W : Type} (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (PqxdhRecordLiftInterface.WorldSpec n) (StateT W ProbComp))
    (query : RegistrationNativeInterface.Spec.Domain)
    (quiet : PqxdhDeploymentSecrecy.coinOrSend (RegistrationNativeInterface.eraseCore query) = true)
    (transcript : List RegistrationNativeInterface.Entry) (e : EA n mlSource KemSK P × Log n) (w : W)
    (held : TokenInv selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify transcript e.1.entry e.2) (y)
    (hy : y ∈ support ((nativeJoint (ghostEnv setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared) (ghostReserve reserveFrame) world
      query).run (e, w))) :
    TokenInv selectedAccept prepared.publicKey prepared.challenge setup.source.crypto mlSource.verify transcript y.2.1.1.entry y.2.1.2 := by
  have notAccept : ∀ raw, query ≠ .inr (.accept raw) := by
    intro raw same
    subst same
    simp [RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
      PqxdhDeploymentSecrecy.coinOrSend] at quiet
  have notBuild : ∀ session payload, query ≠ .inr (.build session payload) := by
    intro session payload same
    subst same
    simp [RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
      PqxdhDeploymentSecrecy.coinOrSend] at quiet
  obtain ⟨sessions, parsed, provider⟩ := native_keep setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper selectedAccept selected prepared reserveFrame world query notAccept notBuild
    (e, w) y hy
  have grown := native_log_grow setup checks representation writer credential view failure allocation reserveRegistration
    reservePeer erased helper selectedAccept selected prepared reserveFrame world query notBuild (e, w) y hy
  refine ⟨parsed.trans held.parsed, fun set => by rw [parsed]; exact held.phase (by rw [← provider]; exact set),
    fun index raw session found => by rw [sessions]; exact held.handles index raw session found,
    fun session payload response found => by rw [sessions]; exact held.builds session payload response found,
    fun index raw session found ready live => held.tokens index raw session found ready (by rw [← sessions]; exact live),
    fun install mem keyId peer => ?_⟩
  have older : install ∈ e.2 := by
    rcases grown.2 install mem with old | ⟨owner, owner_eq⟩
    · exact old
    · rw [peer] at owner_eq
      cases owner_eq
  exact held.peers install older keyId peer

end Step

/-- Every startup record of the World client has no parsed Accept and no Beacon owner. -/
theorem startW_started {n : Nat} {KemSK : Type} {ι : Type} {base : OracleSpec ι} {source : RegistrationNativeMldsa.Source}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat)
    (serverKeyId : U64) (initial : RegistrationNativeExperiment.Initial n KemSK source)

    (hs : some initial ∈ support (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW (n := n) (KemSK := KemSK) setup source ensureInit identityIndex serverKeyId)) :
    initial.state.parsedAccepts = 0 ∧ initial.state.beacons = [] := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW at hs
  simp only [mem_support_bind_iff] at hs
  obtain ⟨constructed, -, hs⟩ := hs
  split at hs
  · simp at hs
  · simp only [mem_support_bind_iff] at hs
    obtain ⟨generated, -, hs⟩ := hs
    split at hs
    · simp at hs
    · simp only [mem_support_bind_iff] at hs
      obtain ⟨-, -, initialized, -, hs⟩ := hs
      split at hs
      · rw [mem_support_pure_iff, Option.some.injEq] at hs
        subst hs
        exact ⟨rfl, rfl⟩
      · simp at hs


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
/-- `ghost_inv` with the start obligation needed only for startup records of the World client (no parsed Accept, no owner) and drawn KEM data, and with these facts returned. -/
theorem ghost_inv_started {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (target : Fin budget.accept × Fin budget.capacity)
    (Inv : RegistrationNativeExperiment.Initial n KemSK source →
      RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK →
      List RegistrationNativeInterface.Entry → EA n source KemSK P × Log n → World n → Prop)
    (start : ∀ initial prepared w, initial.state.parsedAccepts = 0 → initial.state.beacons = [] →
      prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2) →
      Inv initial prepared [] (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, []) w)
    (core : ∀ initial prepared query transcript e w, Inv initial prepared transcript e w →
      ∀ y ∈ support ((nativeJoint (ghostEnvOf configuration initial target.1.val target.2.val prepared)
        (ghostReserve configuration.reserveFrame)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route) query).run (e, w)),
        Inv initial prepared (transcript ++ [⟨.inl query, y.1⟩]) y.2.1 y.2.2)
    (quiet : ∀ initial prepared query transcript e w,
      PqxdhDeploymentSecrecy.coinOrSend (RegistrationNativeInterface.eraseCore query) = true →
      Inv initial prepared transcript e w →
      ∀ y ∈ support ((nativeJoint (ghostEnvOf configuration initial target.1.val target.2.val prepared)
        (ghostReserve configuration.reserveFrame)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route) query).run (e, w)),
        Inv initial prepared transcript y.2.1 y.2.2)
    (secret : ∀ initial prepared transcript e w secrecy reply, Inv initial prepared transcript e w →
      Inv initial prepared (transcript ++ [⟨.inr secrecy, reply⟩]) e w)
    (w₀ : World n) (r : Outcome (EA n source KemSK P × Log n) (Value × Out) × World n)
    (supported : r ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup
      codec route) (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId target)).run w₀))
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (reached : r.1 = some finished) :
    ∃ initial prepared w, initial.state.parsedAccepts = 0 ∧ initial.state.beacons = [] ∧
      prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2) ∧
      Inv initial prepared finished.2.1.2.transcript finished.2.2 w := by
  unfold ghostWork at supported
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨started, hstarted, rest⟩ := supported
  rcases started with ⟨started, w₁⟩
  cases started with
  | none =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
      subst rest
      cases reached
  | some initial =>
      obtain ⟨parsed, owners⟩ := startW_started setup ensureInit identityIndex serverKeyId initial
        (bare_of_run _ _ _ _ hstarted)
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at rest
      obtain ⟨prepared, hprepared, rest⟩ := rest
      have drawn : prepared.1 ∈ support
          (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2) :=
        support_simulate_subset _ _ (bare_of_run _ _ _ _ hprepared)
      obtain ⟨w, held⟩ := program_inv _ _ _ _ _ _ _ _ _ _ _ (Inv initial prepared.1)
        (core initial prepared.1) (quiet initial prepared.1) (secret initial prepared.1) _ _
        (start initial prepared.1 prepared.2 parsed owners drawn) r rest finished reached
      exact ⟨initial, prepared.1, w, parsed, owners, drawn, held⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Token part of the Bridge on actual runs: on every World-run outcome of the decorated known client, the final transcript, entry state and install log satisfy `TokenInv` at the target's Accept ordinal and the drawn KEM challenge data, for a startup record without owners and drawn KEM data. -/
theorem ghost_token_bridge {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (target : Fin budget.accept × Fin budget.capacity) (w₀ : World n)
    (r : Outcome (EA n source KemSK P × Log n) (Value × Out) × World n)
    (supported : r ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup
      codec route) (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId target)).run w₀))
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (reached : r.1 = some finished) :
    ∃ (initial : RegistrationNativeExperiment.Initial n KemSK source)
      (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK),
      initial.state.beacons = [] ∧
      prepared ∈ support (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2) ∧
      TokenInv target.1.val prepared.publicKey prepared.challenge setup.source.crypto source.verify finished.2.1.2.transcript finished.2.2.1.entry
        finished.2.2.2 := by
  obtain ⟨initial, prepared, w, -, owners, drawn, held⟩ := ghost_inv_started configuration bounds first second budget previous
    ensureInit identityIndex serverKeyId codec route target
    (fun _ prepared transcript e _ => TokenInv target.1.val prepared.publicKey prepared.challenge setup.source.crypto source.verify transcript e.1.entry e.2)
    (fun initial prepared w parsed _ _ => token_start target.1.val prepared.publicKey prepared.challenge setup.source.crypto source.verify _ parsed rfl)
    (fun initial prepared query transcript e w held y hy => token_core setup checks configuration.agreement.representation
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
      configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame _ query transcript e w held y hy)
    (fun initial prepared query transcript e w quiet held y hy => token_quiet setup checks
      configuration.agreement.representation (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
      initial.credential configuration.keyView configuration.sealFailure
      (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) target.1.val target.2.val prepared
      configuration.reserveFrame _ query quiet transcript e w held y hy)
    (fun _ prepared transcript e _ secrecy reply held => token_secret target.1.val prepared.publicKey prepared.challenge
      setup.source.crypto source.verify transcript e.1.entry e.2 secrecy reply held)
    w₀ r supported finished reached
  exact ⟨initial, prepared, owners, drawn, held⟩

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.canonWire' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.canonWire

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.parsedCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.parsedCount

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.parsedPublic_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.parsedPublic_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.parsedCount_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.parsedCount_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.parsedCount_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.parsedCount_other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_append_old' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_append_old

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.getElem?_append_cases' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.getElem?_append_cases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_accept_query' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_accept_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_found' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_found

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.take_live

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AccGood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AccGood

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AcceptEntry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.AcceptEntry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.TokenInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.TokenInv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acceptEntry_append' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acceptEntry_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acceptEntry_old' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acceptEntry_old

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acceptEntry_take' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acceptEntry_take

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.token_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.token_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.token_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.token_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.token_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.token_secret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.token_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.token_accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.token_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.token_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.token_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.token_core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.token_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.token_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startW_started' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startW_started

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_inv_started' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_inv_started

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_token_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_token_bridge
