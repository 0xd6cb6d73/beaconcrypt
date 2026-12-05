-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingCounter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingPublication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedEarly
import BeaconcryptCore.Computational.RegistrationNativeParsedTargetActual
import BeaconcryptCore.Computational.RegistrationNativeKemPublicTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation
/-! KEM-first target routing. A target `(a, c)` (`TargetCoordinates.Target`) is a parsed-accept ordinal `a` and a creation index `c`. `builtFor transcript keys a c` says that the session whose accept has parsed ordinal `a` accepted a bundle whose verified PQ key (`encapsulationKey`; by `KemTargetRoutingEncapsulation.accepted_key` it is the only key the archival accept callback can encapsulate to after a successful authentication) is the public key at position `c` of the KEM creation list `keys`. It is computed from the public transcript and the list of created KEM public keys only.

Three facts connect this coordinate to the archival KEM-first experiment `ArchivalIndexedSelection` and to the canonical public designation. `designation_routing`: on every supported run of the actual initialized archival native source, whenever the canonical picker `RegistrationNativeLorCanonical.choose` returns `(a, c)`, `builtFor` holds for the final private pool, the owner at index `c` has private KEM handle `c` and owns pool row `c` (owner index equals KEM creation index, S-SPEC AM-6), and the designated accept is a successful typed accept executed from a native state whose `parsedAccepts` counter is `a`. `selection_unexposed` and `selection_exposed`: the indexed compiler at `selectedAccept = a` routes an encapsulation to the challenge channel only inside callbacks annotated with ordinal `a`, that is with pre-call counter `a`. `selection_first`: the early online service answers the first challenge-channel encapsulation with the challenge pair exactly when its key is the selected public key `pairs[c].1`. Minimality of `c` is deliberately not part of `builtFor`: the designation picks the smallest owner that published the key, which can differ from the smallest creation with that key when two creations share a public key, and the KEM routing substitutes on key equality alone. The program-level composition on `ArchivalIndexedSelection.program` (that the window at ordinal `a` contains exactly one challenge-channel encapsulation and that it is the designated accept's) is not proved here; `KemTargetRoutingEncapsulation` supplies the accept-callback part. No cryptographic assumption, whole-run equality or probability term is used. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget Handle)
open PqxdhKemIndCca
open RegistrationNativeWire (Wire)
open RegistrationNativeSecretWordTargetCall (Call)

/-- The transcript-level encapsulation key of `session`: the verified PQ key of the bundle candidate in the first accept that returned `session` (`KemTargetRoutingEncapsulation.acceptKey` of those accept bytes, `encapsulationKey_accept`). `KemTargetRoutingEncapsulation` proves that the actual archival accept callback encapsulates at most once and, after a successful authentication, only to this key (`typedAccept_encapsulations`, `afterAuthentication_key`, `accepted_key`). Identifying the session's accept bytes with the Low callback that the KEM-first window exposes is not proved here. -/
def encapsulationKey {Reader Response : Type} (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (transcript : List PqxdhDeploymentInterface.Entry) (session : Nat) : Option MlKem768PublicKey := do
  let raw ← PqxdhDeploymentTranscript.acceptOf transcript session
  let accepted ← PqxdhDeploymentTranscript.candidateOf codec raw
  let keys ← PqxdhDeploymentTranscript.acceptedKeys crypto accepted
  pure keys.2.pqKey

/-- KEM-first linkage of target `(a, c)`: the session whose accept has parsed ordinal `a` has transcript-level encapsulation key (`encapsulationKey`) equal to the public key of KEM creation `c`. -/
def builtFor (crypto : Pqxdh.Crypto) (wire : Wire) (transcript : List PqxdhDeploymentInterface.Entry)
    (keys : List MlKem768PublicKey) (a c : Nat) : Prop :=
  ∃ session key, RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire transcript session = some a ∧
    encapsulationKey crypto (RegistrationNativeWire.ledgerCodec wire) transcript session = some key ∧ keys[c]? = some key

/-- The transcript-level encapsulation key is the accept-bytes key of the session's first accept. -/
theorem encapsulationKey_accept {Reader Response : Type} (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (transcript : List PqxdhDeploymentInterface.Entry) (session : Nat) :
    encapsulationKey crypto codec transcript session =
      (PqxdhDeploymentTranscript.acceptOf transcript session).bind
        (RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.acceptKey crypto codec) := by
  simp only [encapsulationKey, RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.acceptKey]
  rfl

private theorem returns_erase (session : Nat) (entry : RegistrationNativeInterface.Entry)
    (found : RegistrationNativePlatformPublicAdapterTargetCoordinates.returns session entry.erase = true) :
    ∃ raw, entry = ⟨.inl (.inr (.accept raw)), some session⟩ := by
  rcases entry with ⟨((coin | command) | secrecy), reply⟩
  · simp [RegistrationNativeInterface.Entry.erase, RegistrationNativePlatformPublicAdapterTargetCoordinates.returns] at found
  · cases command with
    | accept raw =>
      cases reply with
      | none =>
        simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand,
          RegistrationNativePlatformPublicAdapterTargetCoordinates.returns] at found
      | some handle =>
        simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand,
          RegistrationNativePlatformPublicAdapterTargetCoordinates.returns] at found
        subst found
        exact ⟨raw, rfl⟩
    | _ =>
      simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand,
        RegistrationNativePlatformPublicAdapterTargetCoordinates.returns] at found
  · simp [RegistrationNativeInterface.Entry.erase, RegistrationNativePlatformPublicAdapterTargetCoordinates.returns] at found

private theorem parses_erase (wire : Wire) (entry : RegistrationNativeInterface.Entry) :
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parses wire entry.erase = RegistrationNativeEvents.parsedAccept wire entry := by
  rcases entry with ⟨((coin | command) | secrecy), reply⟩
  · rfl
  · cases command <;> rfl
  · rfl

private theorem acceptOf_skip (session : Nat) (entry : PqxdhDeploymentInterface.Entry) (rest : List PqxdhDeploymentInterface.Entry)
    (missing : RegistrationNativePlatformPublicAdapterTargetCoordinates.returns session entry = false) :
    PqxdhDeploymentTranscript.acceptOf (entry :: rest) session = PqxdhDeploymentTranscript.acceptOf rest session := by
  rcases entry with ⟨((coin | command) | secrecy), reply⟩
  · simp [PqxdhDeploymentTranscript.acceptOf]
  · cases command with
    | accept raw =>
      cases reply with
      | none => simp [PqxdhDeploymentTranscript.acceptOf]
      | some handle =>
        have different : handle ≠ session := by
          simpa [RegistrationNativePlatformPublicAdapterTargetCoordinates.returns] using missing
        simp [PqxdhDeploymentTranscript.acceptOf, different]
    | _ => simp [PqxdhDeploymentTranscript.acceptOf]
  · simp [PqxdhDeploymentTranscript.acceptOf]

private theorem ordinal_split (wire : Wire) (session : Nat) : ∀ (offset parsed : Nat) (transcript : List RegistrationNativeInterface.Entry),
    RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom wire session offset
      (transcript.map RegistrationNativeInterface.Entry.erase) = some parsed →
    ∃ pre raw post, transcript = pre ++ ⟨.inl (.inr (.accept raw)), some session⟩ :: post ∧
      offset + RegistrationNativeEvents.parsedAcceptCount wire pre = parsed ∧
      PqxdhDeploymentTranscript.acceptOf (transcript.map RegistrationNativeInterface.Entry.erase) session = some raw
  | _, _, [], found => by simp [RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom] at found
  | offset, parsed, entry :: rest, found => by
    simp only [List.map_cons, RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom] at found
    by_cases hit : RegistrationNativePlatformPublicAdapterTargetCoordinates.returns session entry.erase = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hit)] at found
      obtain ⟨raw, rfl⟩ := returns_erase session entry hit
      refine ⟨[], raw, rest, rfl, ?_, ?_⟩
      · simpa [RegistrationNativeEvents.parsedAcceptCount] using Option.some.inj found
      · simp [PqxdhDeploymentTranscript.acceptOf, RegistrationNativeInterface.Entry.erase,
          RegistrationNativeInterface.eraseCommand]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hit)] at found
      obtain ⟨pre, raw, post, split, counted, accepted⟩ := ordinal_split wire session _ parsed rest found
      refine ⟨entry :: pre, raw, post, by rw [split]; rfl, ?_, ?_⟩
      · rw [parses_erase] at counted
        cases chosen : RegistrationNativeEvents.parsedAccept wire entry <;>
          simp only [chosen, RegistrationNativeEvents.parsedAcceptCount, List.filter_cons, ↓reduceIte,
            Bool.false_eq_true, List.length_cons] at counted ⊢ <;> omega
      · rw [List.map_cons, acceptOf_skip session _ _ (by simpa using hit)]
        exact accepted

/-- The parsed ordinal of a session whose accept bytes decode determines the original accept receipt at exactly that parsed-accept prefix count. -/
theorem accepted_of_parsed (wire : Wire) (transcript : List RegistrationNativeInterface.Entry) (session parsed : Nat)
    (raw : Pqxdh.Bytes) (packet : registration.InitPacket)
    (ordinal : RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire
      (transcript.map RegistrationNativeInterface.Entry.erase) session = some parsed)
    (accepted : PqxdhDeploymentTranscript.acceptOf (transcript.map RegistrationNativeInterface.Entry.erase) session = some raw)
    (decoded : RegistrationNativeWire.readInit wire raw = some packet) :
    RegistrationNativeParsedTargetCanonical.AcceptedAt wire transcript session parsed := by
  obtain ⟨pre, first, post, split, counted, firstAccepted⟩ := ordinal_split wire session 0 parsed transcript ordinal
  have same : first = raw := Option.some.inj (firstAccepted.symm.trans accepted)
  subst same
  exact ⟨pre, first, packet, post, split, by simpa using counted, decoded, accepted⟩

private theorem bundle_mem (transcript : List PqxdhDeploymentInterface.Entry) (owner : Nat) (raw : Pqxdh.Bytes)
    (found : PqxdhDeploymentTranscript.bundleOf transcript owner = some raw) :
    (⟨.inl (.inr (.bundle owner)), some raw⟩ : PqxdhDeploymentInterface.Entry) ∈ transcript := by
  obtain ⟨entry, member, value⟩ := List.exists_of_findSome?_eq_some found
  rcases entry with ⟨((coin | command) | secrecy), reply⟩
  · cases value
  · cases command with
    | bundle index =>
        cases reply with
        | none => cases value
        | some encoded =>
            simp only at value
            split at value
            · rename_i same
              simp only [Option.some.injEq] at value
              subst same value
              exact member
            · cases value
    | _ => cases value
  · cases value

private theorem erased_bundle (entry : RegistrationNativeInterface.Entry) (owner : Nat) (raw : Pqxdh.Bytes)
    (same : entry.erase = (⟨.inl (.inr (.bundle owner)), some raw⟩ : PqxdhDeploymentInterface.Entry)) :
    RegistrationNativePrekeyPublicationTrace.publication entry = some (owner, raw) := by
  rcases entry with ⟨((coin | command) | secrecy), reply⟩
  · cases same
  · cases command <;> cases same
    rfl
  · cases same

section Designation
variable {n : Nat} {I KemSK Platform E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (reservePackets : Usize → StateT Platform ProbComp (core.result.Result Unit E))
local notation "wire" => RegistrationNativePlatformConcreteSource.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "typedAt" created:max credential:max => RegistrationNativePlatformOrdinaryKemClientJournal.actual setup checks wire route representation
  created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper
  (RegistrationNativePlatformConcreteSource.writer reservePackets)

/-- Public designation routing (Farch FA-23 index alignment, AM-6). On every supported full-ledger run of the actual initialized archival native source, if the canonical picker returns target `(a, c)`, then the designated session's accept has parsed ordinal `a` and encapsulates to the public key of KEM creation `c` (`builtFor` on the final private pool), the owner at index `c` has KEM handle `c` and owns pool row `c` (a genuinely generated pair with its stored public key), and that accept is a successful typed accept run from a native state whose parsed-accept counter is exactly `a`, which is the ordinal the archival KEM-first compiler exposes. -/
theorem designation_routing (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (started : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId))
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) A) (previous : Platform)
    (result : A × (RegistrationNativeLedger.State × (Native × Platform)))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run setup.source.crypto canonical
      initial.created.server.server.metadata.sender bounds (typedAt initial.created initial.credential) mode work (initial.state, previous)))
    (budget : Budget) (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget)
    (chosen : RegistrationNativeLorCanonical.choose setup.source.crypto canonical initial.created.server.server.metadata.sender budget
      result.2.1 = some target) :
    ∃ handle session, PqxdhRecordLiftIdeal.firstTest result.2.1.ledger.transcript = some handle ∧
      PqxdhDeploymentTranscript.designateIn setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical)
        initial.created.server.server.metadata.sender budget result.2.1.ledger.transcript handle = some (session, target.2) ∧
      builtFor setup.source.crypto canonical result.2.1.ledger.transcript (result.2.2.1.pool.keys.map Prod.fst) target.1.val target.2.val ∧
      (∃ owner pair, result.2.2.1.beacons[target.2.val]? = some owner ∧ owner.kemHandle = target.2.val ∧
        result.2.2.1.pool.keys[target.2.val]? = some pair ∧ pair.1 = owner.kemPublic ∧
        pair ∈ support (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen)) ∧
      ∃ call : Call (Native × Platform) (typedAt initial.created initial.credential) (fun current => current.1.parsedAccepts)
          canonical target.1.val result.2.1.transcript session.val,
        call.first.1.parsedAccepts = target.1.val := by
  have consistent : RegistrationNativeLedger.Consistent result.2.1 :=
    RegistrationNativeFullCompiler.ledger_projection _ _ _ _ _ _ _ _ result supported
  obtain ⟨handle, session, tested, designated, ordinal⟩ :=
    RegistrationNativePlatformPublicAdapterTargetCoordinates.choose_parsed setup.source.crypto canonical
      initial.created.server.server.metadata.sender budget result.2.1 consistent target chosen
  have plain := PqxdhDeploymentKemTransfer.designateIn_some setup.source.crypto _ initial.created.server.server.metadata.sender budget _
    handle (session, target.2) designated
  obtain ⟨raw, accepted, keys, published, acceptFound, candidateFound, keysFound, publishedFound, keyFound⟩ :=
    PqxdhDeploymentKemTransfer.designate_keys setup.source.crypto _ initial.created.server.server.metadata.sender _ handle
      session.val target.2.val plain
  obtain ⟨publishedRaw, bundleFound, publishedRead⟩ := Option.bind_eq_some_iff.mp publishedFound
  have member := bundle_mem _ target.2.val publishedRaw bundleFound
  rw [consistent] at member
  obtain ⟨entry, nativeMember, erasedEq⟩ := List.mem_map.mp member
  have keysHold := RegistrationNativePlatformPublicAdapterKemTargetRoutingPublication.run_keys setup checks route representation
    initial.created initial.credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    bounds mode work (initial.state, previous) result supported
  obtain ⟨owner, publishedPacket, ownerAt, publishedParsed, publishedKey⟩ :=
    keysHold entry nativeMember target.2.val publishedRaw (erased_bundle entry _ _ erasedEq)
  rw [RegistrationNativeKemPublicTarget.candidate_read canonical publishedRaw publishedPacket publishedParsed] at publishedRead
  have pubEq := Option.some.inj publishedRead
  rw [← pubEq] at keyFound
  have actualKey := RegistrationNativeKemPublicTarget.published_key publishedPacket owner.kemPublic publishedKey
  have sameKey : keys.2.pqKey = owner.kemPublic := Option.some.inj (keyFound.symm.trans actualKey)
  have aligned := RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.run_aligned setup checks wire route representation
    initial.created initial.credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper
    (RegistrationNativePlatformConcreteSource.writer reservePackets) setup.source.crypto canonical initial.created.server.server.metadata.sender
    bounds mode work (initial.state, previous)
    (RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.start_aligned setup ensureInit identityIndex serverKeyId initial started)
    result supported
  obtain ⟨handleEq, pair, row, publicKey, generated⟩ :=
    RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.owner_row setup result.2.2.1 aligned target.2.val owner ownerAt
  have built : builtFor setup.source.crypto canonical result.2.1.ledger.transcript (result.2.2.1.pool.keys.map Prod.fst)
      target.1.val target.2.val := by
    refine ⟨session.val, keys.2.pqKey, ordinal, ?_, ?_⟩
    · simp [encapsulationKey, acceptFound, candidateFound, keysFound]
    · rw [List.getElem?_map, row, Option.map_some, publicKey, sameKey]
  obtain ⟨packet, parsed⟩ := RegistrationNativeParsedTarget.candidate_parsed canonical raw accepted candidateFound
  rw [consistent] at ordinal acceptFound
  have acceptedAt := accepted_of_parsed canonical result.2.1.transcript session.val target.1.val raw packet ordinal acceptFound parsed
  have zero := RegistrationNativeParsedTargetActual.start_counter setup source ensureInit identityIndex serverKeyId initial started
  obtain ⟨call, _⟩ := RegistrationNativePlatformPublicAdapterKemTargetRoutingCounter.selection_parsed setup checks wire route representation
    initial.created initial.credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper
    (RegistrationNativePlatformConcreteSource.writer reservePackets) setup.source.crypto canonical initial.created.server.server.metadata.sender
    bounds mode work (initial.state, previous) zero result supported session.val target.1.val acceptedAt
  exact ⟨handle, session, tested, designated, built, ⟨owner, pair, ownerAt, handleEq, row, publicKey, generated⟩, call, call.selected⟩
example (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (started : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId))
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) A) (previous : Platform)
    (result : A × (RegistrationNativeLedger.State × (Native × Platform)))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run setup.source.crypto canonical
      initial.created.server.server.metadata.sender bounds (typedAt initial.created initial.credential) mode work (initial.state, previous)))
    (budget : Budget) (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget)
    (chosen : RegistrationNativeLorCanonical.choose setup.source.crypto canonical initial.created.server.server.metadata.sender budget
      result.2.1 = some target) :
    builtFor setup.source.crypto canonical result.2.1.ledger.transcript (result.2.2.1.pool.keys.map Prod.fst) target.1.val target.2.val :=
  (designation_routing setup checks route representation view failure allocation reserveRegistration reservePeer reserveFrame erased helper
    reservePackets ensureInit identityIndex serverKeyId initial started bounds mode work previous result supported budget target chosen).choose_spec.choose_spec.2.2.1
end Designation

section Selection
variable {κ V : Type} {ambient : OracleSpec κ} {KemSK : Type}

/-- The challenge channel of a routed ordinary-KEM interface: the encapsulations that the early KEM service may answer with the challenge. -/
def Challenged : (RegistrationNativeKemInterface.Spec (ambient + RegistrationNativeKemInterface.EncapsulationSpec) KemSK).Domain → Prop
  | .inr (.inr _) => True
  | _ => False

instance challengedDecidable : DecidablePred (Challenged (ambient := ambient) (KemSK := KemSK)) := fun query => by
  rcases query with query | (query | key)
  · exact isFalse (fun impossible => impossible)
  · exact isFalse (fun impossible => impossible)
  · exact isTrue trivial

private theorem route_quiet (work : OracleComp (RegistrationNativeKemInterface.Spec ambient KemSK) V) :
    (simulateQ (RegistrationNativeKemRouting.route (ambient := ambient) (KemSK := KemSK) false) work).IsQueryBoundP
      (Challenged (ambient := ambient) (KemSK := KemSK)) 0 := by
  induction work using OracleComp.inductionOn with
  | pure value => simp
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases query with query | (query | key) <;>
      simp only [RegistrationNativeKemRouting.route, Bool.false_eq_true, ↓reduceIte] <;>
      exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (fun impossible => impossible), fun reply => by simpa [Challenged] using ih reply⟩

variable {n : Nat} {I E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- KEM-first selection outside the window: a Low callback whose annotated pre-call counter differs from `selectedAccept` never reaches the challenge channel; all of its encapsulations stay ordinary public encapsulations. -/
theorem selection_unexposed (setup : Setup base KemSK) (checks : Checks) (selectedAccept ordinal : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (other : ordinal ≠ selectedAccept) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile (n := n) (source := source) (E := E) setup checks selectedAccept
      (.inl (ordinal, query))).IsQueryBoundP (Challenged (ambient := RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.RootAmbient
        (n := n) (source := source) (E := E)) (KemSK := KemSK)) 0 := by
  have hidden : RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed (n := n) (source := source) selectedAccept
      (.inl (ordinal, query)) = false := by
    simp [RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed, other]
  unfold RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile
  rw [hidden]
  unfold RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile
  rw [QueryImpl.simulateQ_compose]
  exact route_quiet _

/-- KEM-first selection inside the window: a Low callback annotated with pre-call counter `selectedAccept` is the actual root callback with every encapsulation sent to the challenge channel. -/
theorem selection_exposed (setup : Setup base KemSK) (checks : Checks) (selectedAccept : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) setup checks
        selectedAccept (.inl (selectedAccept, query)) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile true)
        (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root setup checks (.inl (selectedAccept, query))) := by
  simp [RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.exposed]

/-- The early online service answers the first challenge-channel encapsulation with the challenge pair exactly when its key is the selected public key, and genuinely encapsulates otherwise. -/
theorem selection_first {Auxiliary : Type} (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (other : QueryImpl ambient (StateT Auxiliary ProbComp)) (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (key : MlKem768PublicKey)
    (before : RegistrationNativeKemEarlyOnline.BaseState Auxiliary KemSK) :
    (RegistrationNativeKemEarlyOnline.online baseImpl kem other selected pairs publicKey challenge candidate (.inr (.inr key))).run
        (before, none) = (do
      let _ ← $ᵗ MlKemSharedSecret
      let reply ← if key = publicKey then pure (challenge, candidate)
        else simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl baseImpl) (kem.encaps key)
      pure (reply, (before, some (challenge, candidate)))) := rfl

/-- Unpacking `builtFor` at the selected pool key: if target `(a, c)` is `builtFor` the creation list whose `c`-th key is `publicKey`, then the accept with parsed ordinal `a` has transcript-level encapsulation key `publicKey`. This is a definitional step only; the program-level statement that the KEM-first experiment at `(a, c)` challenges exactly this encapsulation is not proved in this module. -/
theorem builtFor_selected (crypto : Pqxdh.Crypto) (wire : Wire) (transcript : List PqxdhDeploymentInterface.Entry)
    (keys : List MlKem768PublicKey) (a c : Nat) (publicKey : MlKem768PublicKey) (built : builtFor crypto wire transcript keys a c)
    (selected : keys[c]? = some publicKey) :
    ∃ session, RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire transcript session = some a ∧
      encapsulationKey crypto (RegistrationNativeWire.ledgerCodec wire) transcript session = some publicKey := by
  obtain ⟨session, key, ordinal, encapsulated, found⟩ := built
  have same : key = publicKey := Option.some.inj (found.symm.trans selected)
  exact ⟨session, ordinal, same ▸ encapsulated⟩
end Selection

example (crypto : Pqxdh.Crypto) (wire : Wire) (transcript : List PqxdhDeploymentInterface.Entry)
    (pairs : List (MlKem768PublicKey × Unit)) (a c : Nat) (pair : MlKem768PublicKey × Unit)
    (built : builtFor crypto wire transcript (pairs.map Prod.fst) a c) (row : pairs[c]? = some pair) :
    ∃ session, RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire transcript session = some a ∧
      encapsulationKey crypto (RegistrationNativeWire.ledgerCodec wire) transcript session = some pair.1 :=
  builtFor_selected crypto wire transcript _ a c pair.1 built (by rw [List.getElem?_map, row]; rfl)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.builtFor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.builtFor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.accepted_of_parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.accepted_of_parsed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.designation_routing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.designation_routing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.Challenged' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.Challenged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.challengedDecidable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.challengedDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.selection_unexposed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.selection_unexposed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.selection_exposed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.selection_exposed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.selection_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.selection_first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.builtFor_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.builtFor_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey_accept
