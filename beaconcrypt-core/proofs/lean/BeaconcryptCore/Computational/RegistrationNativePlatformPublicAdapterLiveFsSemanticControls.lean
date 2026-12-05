-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls
/-! Event-level semantic controls for the live forward-secrecy record event, stated against the concrete witness and the actual live read function. A target is a function of the outcome, so a test on another Beacon owner (a different KEM creation), in the opposite direction or at another depth is never eligible at the original target. Linked Server tokens are addressed by registration-session handles, not by the accept ordinal of the session coordinate: a read through the session handle breaks structural freshness, while a token address that is not a linked session handle leaves it unchanged even when it equals the accept ordinal. Freshness is antitone along history extension, so a disclosure stays in force after the field is consumed. Byte-equal aliases of blocked values break freshness under every owner and field name, including identity seeds and DH scalars equal to the session root or an initial-chain half, and the whole source lineage of the tested input and its message key are blocked by the concrete witness. A retained skipped key with blocked bytes, a live target KEM secret and a retained linked token break freshness when actually read. Erased, aborted, consumed and missing fields read back as `none` and leave freshness unchanged. A live-read reply is exactly one of seven typed secret payloads, so no read returns a source Store, journal, RNG state or application plaintext. A further admitted test on the challenge session makes every target ineligible. These are bookkeeping facts about the event definitions, the witness and the read function, not security statements. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsEvents
open RegistrationNativePlatformPublicAdapterLiveFsEventControls (rejected_read_fresh kem_read_not_fresh
  token_root_read_not_fresh token_input_read_not_fresh ancestor_read_not_fresh target_material_read_not_fresh)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History Request Secret note RecordOwner BeaconField beaconSecret)
open RegistrationNativePlatformPublicAdapterLiveDisclosure renaming read → liveRead
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Birth)
open RegistrationNativePlatformPublicAdapterSourceRuntime (Objects)
open PqxdhDeploymentInterface (Budget)
open RawCtxSourceChainHandles (chainOf materialOf)
open ratchet (RatchetChain RatchetMaterial)

section Events
variable {source : RegistrationNativeMldsa.Source} {KemSK Value Log Reader Response : Type} {budget : Budget}

/-- Target control for every witness function: if the witness names a target that differs from `τ` in its session coordinate, its direction or its depth, the outcome is not eligible at `τ`. -/
theorem other_target_ineligible (witness : WitnessFn budget source KemSK Value Log)
    (filter : RegistrationNativeLorEvents.Filter Value) (τ : Target budget)
    (value : Value × RegistrationNativeLedger.State) (log : Log) (h : History source KemSK) (w : Witness budget)
    (found : witness value log h = some w)
    (other : w.target.session ≠ τ.session ∨ w.target.direction ≠ τ.direction ∨ w.target.depth ≠ τ.depth) :
    eligibleAt witness filter τ value log h = false := by
  rw [Bool.eq_false_iff]
  intro eligible
  obtain ⟨w', found', same⟩ := eligibleAt_target witness filter τ value log h eligible
  rw [found] at found'
  cases found'
  subst same
  rcases other with other | other | other <;> exact other rfl

/-- Session-handle control: a linked token read through its registration-session handle is never structurally fresh, whatever accept ordinal the session coordinate carries. -/
theorem session_token_not_structFresh (w : Witness budget) (h : History source KemSK) (session : Nat)
    (linked : session ∈ w.tokens) (secret : Secret source KemSK) :
    ¬ StructFresh w (note (.tokenRoot session) (some secret) h) ∧
      ¬ StructFresh w (note (.tokenInput session) (some secret) h) :=
  ⟨fun fresh => (((structFresh_note w h _ _).mp fresh).2 rfl).2 session linked |>.1 rfl,
    fun fresh => (((structFresh_note w h _ _).mp fresh).2 rfl).2 session linked |>.2 rfl⟩

/-- Accept-ordinal control: a token address that is not a linked session handle leaves the structural clause unchanged, whatever the reply. -/
theorem unlinked_token_structFresh (w : Witness budget) (h : History source KemSK) (address : Nat)
    (unlinked : address ∉ w.tokens) (reply : Option (Secret source KemSK)) :
    (StructFresh w (note (.tokenRoot address) reply h) ↔ StructFresh w h) ∧
      (StructFresh w (note (.tokenInput address) reply h) ↔ StructFresh w h) := by
  constructor <;> rw [structFresh_note] <;>
    refine ⟨fun fresh => fresh.1, fun fresh => ⟨fresh, fun _ => ⟨by simp, fun t present => ⟨?_, ?_⟩⟩⟩⟩ <;>
    first
    | (intro same; cases same; exact unlinked present)
    | simp

/-- Raw-accept versus session-handle confusion: when the only linked token is a session handle that differs from the accept ordinal of the target session, reading the token at the accept ordinal keeps structural freshness, while reading it at the session handle breaks it. -/
theorem accept_ordinal_confusion (w : Witness budget) (h : History source KemSK) (session : Nat)
    (single : w.tokens = [session]) (distinct : w.target.session.1.val ≠ session)
    (reply : Option (Secret source KemSK)) (secret : Secret source KemSK) :
    (StructFresh w (note (.tokenRoot w.target.session.1.val) reply h) ↔ StructFresh w h) ∧
      ¬ StructFresh w (note (.tokenRoot session) (some secret) h) :=
  ⟨(unlinked_token_structFresh w h _ (by rw [single]; simpa using distinct) reply).1,
    (session_token_not_structFresh w h session (by rw [single]; exact List.mem_singleton_self _) secret).1⟩

/-- Persistence control: freshness of an extended history implies freshness of every history whose observations are a prefix of it, so an earlier disclosure is never forgotten. -/
theorem fresh_of_prefix (w : Witness budget) (h later : History source KemSK)
    (extended : h.observations <+: later.observations) (fresh : Fresh w later) : Fresh w h := by
  obtain ⟨rest, same⟩ := extended
  refine ⟨fun entry present some => fresh.1 entry (by rw [← same]; exact List.mem_append_left rest present) some, ?_⟩
  intro value blocked present
  apply fresh.2 value blocked
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known, List.nil_append] at present ⊢
  rw [← same, List.flatMap_append]
  exact List.mem_append_left _ present

/-- Byte-alias controls: a message key, identity seed or DH scalar whose bytes equal a blocked value breaks freshness, whatever request returned it. -/
theorem byte_aliases_not_fresh (w : Witness budget) (h : History source KemSK) (request : Request) :
    (∀ value : RatchetMaterial, (⟨value.key.bytes⟩ : RatchetChain) ∈ w.blocked →
      ¬ Fresh w (note request (some (.material value)) h)) ∧
    (∀ seed : PqxdhJointIdentity.IdentitySeed, (⟨PqxdhRootTableInitialization.rootArray seed⟩ : RatchetChain) ∈ w.blocked →
      ¬ Fresh w (note request (some (.identity seed)) h)) ∧
    (∀ scalar : PqxdhJointGapDh.ScalarBytes, (⟨PqxdhRootTableInitialization.rootArray scalar⟩ : RatchetChain) ∈ w.blocked →
      ¬ Fresh w (note request (some (.dh scalar)) h)) :=
  ⟨fun value key fresh => RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.material_alias_not_fresh
      w.blocked [] h request value key fresh.2,
    fun seed key fresh => RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.identity_alias_not_fresh
      w.blocked [] h request seed key fresh.2,
    fun scalar key fresh => RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.dh_alias_not_fresh
      w.blocked [] h request scalar key fresh.2⟩

/-- Initial-alias control for the concrete blocked list: an identity seed or DH scalar whose bytes equal the session root or either initial-chain half breaks freshness under every request. -/
theorem initial_alias_not_fresh (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (birth : Birth) (position : Nat)
    (w : Witness budget) (blockedEq : w.blocked = RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked crypto birth position)
    (h : History source KemSK) (request : Request) (value : PqxdhJointIdentity.IdentitySeed)
    (initial : (⟨PqxdhRootTableInitialization.rootArray value⟩ : RatchetChain) ∈
      [birth.root, chainOf crypto id (.initialFirst (.root birth.root)), chainOf crypto id (.initialSecond (.root birth.root))]) :
    ¬ Fresh w (note request (some (.identity value)) h) ∧ ¬ Fresh w (note request (some (.dh value)) h) := by
  have key : (⟨PqxdhRootTableInitialization.rootArray value⟩ : RatchetChain) ∈ w.blocked := by
    obtain ⟨root, first, next⟩ := RegistrationNativePlatformPublicAdapterLiveFsWitness.initial_blocked crypto birth position
    rw [blockedEq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at initial
    rcases initial with same | same | same <;> rw [same] <;> assumption
  exact ⟨(byte_aliases_not_fresh w h request).2.1 value key, (byte_aliases_not_fresh w h request).2.2 value key⟩

/-- Lineage control for the concrete blocked list: every ancestor chain of the tested input, and the tested message key, break freshness under every request. -/
theorem lineage_reads_not_fresh (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (birth : Birth) (position : Nat)
    (w : Witness budget) (blockedEq : w.blocked = RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked crypto birth position)
    (h : History source KemSK) (request : Request) :
    (∀ ancestor ∈ RawCtxLiveLineage.lineage
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput birth position),
      ¬ Fresh w (note request (some (.chain (chainOf crypto id ancestor))) h)) ∧
    ¬ Fresh w (note request (some (.material (materialOf crypto id
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput birth position)))) h) := by
  have covers := RegistrationNativePlatformPublicAdapterLiveFsWitness.forbidden_subset crypto birth position
  rw [← blockedEq] at covers
  exact ⟨fun ancestor present => ancestor_read_not_fresh crypto id _ ancestor present w covers h request,
    target_material_read_not_fresh crypto id _ w covers h request⟩

/-- Live-reply typing control: the reply type `Secret` is equivalent to the sum of seven typed payloads (identity seed, ML-DSA signing key, DH scalar, KEM secret, chain, message material, root input). In particular no reply is a source Store, a journal, an RNG state, a platform backend or application plaintext. -/
def secretPayload : Secret source KemSK ≃ (PqxdhJointIdentity.IdentitySeed ⊕ source.SigningKey ⊕
    PqxdhJointGapDh.ScalarBytes ⊕ KemSK ⊕ RatchetChain ⊕ RatchetMaterial ⊕ pqxdh.RootKeyInput) where
  toFun
    | .identity seed => .inl seed
    | .mldsa secret => .inr (.inl secret)
    | .dh scalar => .inr (.inr (.inl scalar))
    | .kem secret => .inr (.inr (.inr (.inl secret)))
    | .chain chain => .inr (.inr (.inr (.inr (.inl chain))))
    | .material value => .inr (.inr (.inr (.inr (.inr (.inl value)))))
    | .rootInput input => .inr (.inr (.inr (.inr (.inr (.inr input)))))
  invFun
    | .inl seed => .identity seed
    | .inr (.inl secret) => .mldsa secret
    | .inr (.inr (.inl scalar)) => .dh scalar
    | .inr (.inr (.inr (.inl secret))) => .kem secret
    | .inr (.inr (.inr (.inr (.inl chain)))) => .chain chain
    | .inr (.inr (.inr (.inr (.inr (.inl value))))) => .material value
    | .inr (.inr (.inr (.inr (.inr (.inr input))))) => .rootInput input
  left_inv secret := by cases secret <;> rfl
  right_inv payload := by rcases payload with _ | _ | _ | _ | _ | _ | _ <;> rfl

/-- Single-test control on the actual ledger callback: after a further admitted test on the challenge session of a ledger that had already admitted a test, every target is ineligible and both record events are false, for every witness function. -/
theorem further_test_ineligible (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (ledger : PqxdhDeploymentSecrecy.Ledger)
    (session : PqxdhDeploymentSecrecy.TestState) (tested : ledger.test = some session) (admitted : 1 ≤ session.count)
    (handle : PqxdhDeploymentInterface.Handle) (left right : Pqxdh.Bytes)
    (admissible : PqxdhDeploymentSecrecy.Admissible left right)
    (same : PqxdhDeploymentSecrecy.SameSession crypto codec serverKid ledger.transcript session.first handle)
    (witness : WitnessFn budget source KemSK Value Log) (filter : RegistrationNativeLorEvents.Filter Value)
    (guess : Value → Bool) (winning : Bool) :
    ∀ result ∈ support ((PqxdhDeploymentSecrecy.ledgerImpl crypto codec serverKid bounds
        (.inr (.test handle left right))).run ledger),
      ∀ (value : Value × RegistrationNativeLedger.State) (log : Log) (h : History source KemSK),
        value.2.ledger = result.2 →
          (∀ τ, eligibleAt witness filter τ value log h = false) ∧ record witness filter guess winning value log h = false := by
  intro result present value log h current
  have counted := RegistrationNativePlatformPublicAdapterLiveFsEventControls.ledger_further_admitted crypto codec serverKid
    bounds ledger session tested handle left right admissible same result present
  rw [← current] at counted
  obtain ⟨next, nextTest, nextCount⟩ := Option.map_eq_some_iff.mp counted
  refine ⟨fun τ => RegistrationNativePlatformPublicAdapterLiveFsEventControls.second_test_ineligible witness filter τ value
    log h next nextTest (by omega), ?_⟩
  exact RegistrationNativePlatformPublicAdapterLiveFsEventControls.second_test_record witness filter guess winning value log h
    next nextTest (by omega)

end Events

section Reads
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type} {source : RegistrationNativeMldsa.Source} {budget : Budget}

/-- Erasure control: an established or aborted Beacon reads back `none` at every Beacon field, and that read leaves freshness unchanged. -/
theorem erased_beacon_read_fresh (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (objects : Objects R) (index : Nat)
    (stored : beaconcrypt_public_wrapper.beacon.Beacon) (found : objects.beacons index = some stored)
    (erased : (∃ control binding manager, stored.state = .Established control binding manager) ∨
      ∃ control, stored.state = .Aborted control)
    (field : BeaconField) (w : Witness budget) (h : History source KemSK) :
    liveRead view views (.beacon index field) objects = none ∧
      (Fresh w (note (.beacon index field) (liveRead view views (.beacon index field) objects) h) ↔ Fresh w h) := by
  have absent : liveRead view views (.beacon index field) objects = none := by
    simp only [liveRead, found, Option.bind_some]
    rcases erased with ⟨control, binding, manager, state⟩ | ⟨control, state⟩ <;> rw [state]
    · exact RegistrationNativePlatformPublicAdapterLiveDisclosure.erased_beacon_fields view control binding manager field
    · exact RegistrationNativePlatformPublicAdapterLiveDisclosure.aborted_beacon_fields view control field
  exact ⟨absent, by rw [absent]; exact rejected_read_fresh w h _⟩

/-- Consumption control: after a token is moved out of the source Store, both of its addresses read back `none` and those reads leave freshness unchanged. -/
theorem consumed_token_read_fresh (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R P)
    (session : Nat) (w : Witness budget) (h : History source KemSK) :
    ∀ request ∈ [Request.tokenRoot session, .tokenInput session],
      liveRead view views request (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
          (RegistrationNativePlatformPublicAdapterStore.move before session)) = none ∧
        (Fresh w (note request (liveRead view views request (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
          (RegistrationNativePlatformPublicAdapterStore.move before session))) h) ↔ Fresh w h) := by
  have consumed := RegistrationNativePlatformPublicAdapterLiveDisclosure.consumed_token view views before session
  intro request present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact ⟨consumed.1, by rw [consumed.1]; exact rejected_read_fresh w h _⟩
  · exact ⟨consumed.2, by rw [consumed.2]; exact rejected_read_fresh w h _⟩

/-- Forgotten-disclosure control: a linked token root read before the token was consumed keeps every later history stale, although the consumed token now reads back `none`. -/
theorem consumed_disclosure_persists (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R P)
    (session : Nat) (w : Witness budget) (linked : session ∈ w.tokens) (h : History source KemSK)
    (secret : Secret source KemSK) (later : History source KemSK)
    (extended : (note (.tokenRoot session) (some secret) h).observations <+: later.observations) :
    liveRead view views (.tokenRoot session) (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterStore.move before session)) = none ∧ ¬ Fresh w later :=
  ⟨(RegistrationNativePlatformPublicAdapterLiveDisclosure.consumed_token view views before session).1,
    fun fresh => token_root_read_not_fresh w h session linked secret (fresh_of_prefix w _ later extended fresh)⟩

/-- Missing-kernel control: an owner without a live kernel reads back `none` for its chains and skipped keys, and those reads leave freshness unchanged. -/
theorem missing_kernel_read_fresh (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (owner : RecordOwner) (objects : Objects R) (sequence : U64)
    (missing : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner objects = none)
    (w : Witness budget) (h : History source KemSK) :
    ∀ request ∈ [Request.sendChain owner, .receiveChain owner, .skipped owner sequence],
      liveRead view views request objects = none ∧
        (Fresh w (note request (liveRead view views request objects) h) ↔ Fresh w h) := by
  obtain ⟨send, receive, skipped⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosure.missing_kernel view views owner objects sequence missing
  intro request present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl
  · exact ⟨send, by rw [send]; exact rejected_read_fresh w h _⟩
  · exact ⟨receive, by rw [receive]; exact rejected_read_fresh w h _⟩
  · exact ⟨skipped, by rw [skipped]; exact rejected_read_fresh w h _⟩

/-- Retained skipped-key control: an actually retained skipped key whose bytes are blocked is returned by the skipped read of any owner and breaks freshness. -/
theorem retained_skipped_not_fresh (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (owner : RecordOwner) (objects : Objects R)
    (current : ratchet.concrete.ConcreteRatchetKernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner objects = some current)
    (sequence : U64) (value : RatchetMaterial) (retained : RawCtxProtocolReveals.skippedKey current sequence = .Some value)
    (w : Witness budget) (aliased : (⟨value.key.bytes⟩ : RatchetChain) ∈ w.blocked) (h : History source KemSK) :
    liveRead view views (.skipped owner sequence) objects = some (.material value) ∧
      ¬ Fresh w (note (.skipped owner sequence) (liveRead view views (.skipped owner sequence) objects) h) := by
  have reply : liveRead view views (.skipped owner sequence) objects = some (.material value) := by
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosure.skipped_exact view views owner objects current sequence selected,
      retained]
  exact ⟨reply, by rw [reply]; exact (byte_aliases_not_fresh w h _).1 value aliased⟩

/-- Live KEM control: while the target Beacon's KEM key is live, the actual KEM read returns it and breaks freshness. -/
theorem live_kem_read_not_fresh (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (objects : Objects R) (w : Witness budget)
    (stored : beaconcrypt_public_wrapper.beacon.Beacon) (found : objects.beacons w.owner = some stored)
    (secret : Secret source KemSK) (live : beaconSecret view .kem stored.state = some secret) (h : History source KemSK) :
    liveRead view views (.beacon w.owner .kem) objects = some secret ∧
      ¬ Fresh w (note (.beacon w.owner .kem) (liveRead view views (.beacon w.owner .kem) objects) h) := by
  have reply : liveRead view views (.beacon w.owner .kem) objects = some secret := by
    simp only [liveRead, found, Option.bind_some, live]
  exact ⟨reply, by rw [reply]; exact kem_read_not_fresh w h secret⟩

/-- Linked-token control: while a linked token is retained, the actual reads of its root and root input break freshness. -/
theorem retained_token_read_not_fresh (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (objects : Objects R) (w : Witness budget) (session : Nat)
    (linked : session ∈ w.tokens) (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (found : objects.tokens session = some token) (h : History source KemSK) :
    ¬ Fresh w (note (.tokenRoot session) (liveRead view views (.tokenRoot session) objects) h) ∧
      ¬ Fresh w (note (.tokenInput session) (liveRead view views (.tokenInput session) objects) h) := by
  obtain ⟨root, input⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosure.token_source view views objects session token found
  rw [root, input]
  exact ⟨token_root_read_not_fresh w h session linked _, token_input_read_not_fresh w h session linked _⟩

end Reads

section Concrete
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
open RegistrationNativePlatformPublicAdapterLiveFsWitness (witness direction native)
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Trace (n := n) configuration created credential

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Concrete target control: an eligible target of the concrete witness has the direction of the tested handle, the send counter of the tested kernel as its depth, and, for a tested Beacon owner, that owner's own KEM handle as its KEM creation. -/
theorem eligible_target (budget : Budget) {Value : Type} (filter : RegistrationNativeLorEvents.Filter Value)
    (τ : Target budget) (value : Value × RegistrationNativeLedger.State) (trace : Trace) (h : History source KemSK)
    (eligible : eligibleAt (witness configuration created credential budget) filter τ value trace h = true) :
    ∃ snapshot origin current, trace.2.head? = some snapshot ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration created credential snapshot =
        some (origin, current) ∧
      τ.direction = direction snapshot.scope.handle ∧ τ.depth.val = current.refined.control.send_sequence.val ∧
      ∀ index, snapshot.scope.handle = .owner index →
        ((native configuration created credential snapshot).beacons.map RegistrationNativeBeaconFrontend.Owner.kemHandle)[index]? =
          some τ.session.2.val := by
  obtain ⟨w, found, rfl⟩ := eligibleAt_target _ filter τ value trace h eligible
  obtain ⟨snapshot, origin, current, _, head, chosen, _, _, _, directed, depth, _⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsWitness.witness_spec configuration created credential budget value trace h w found
  obtain ⟨snapshot', _, head', _, _, owned, own, _⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsWitness.linkage_selection configuration created credential budget value trace h w found
  rw [head] at head'
  cases head'
  refine ⟨snapshot, origin, current, head, chosen, directed, depth, fun index tested => ?_⟩
  rw [← own index tested]
  exact owned

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Wrong-direction control: a target whose direction is not the sending role of the tested handle is ineligible. -/
theorem other_direction_ineligible (budget : Budget) {Value : Type} (filter : RegistrationNativeLorEvents.Filter Value)
    (τ : Target budget) (value : Value × RegistrationNativeLedger.State) (trace : Trace) (h : History source KemSK)
    (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) configuration created credential)
    (head : trace.2.head? = some snapshot) (other : τ.direction ≠ direction snapshot.scope.handle) :
    eligibleAt (witness configuration created credential budget) filter τ value trace h = false := by
  rw [Bool.eq_false_iff]
  intro eligible
  obtain ⟨snapshot', _, _, head', _, directed, _⟩ := eligible_target configuration created credential budget filter τ value trace h eligible
  rw [head] at head'
  cases head'
  exact other directed

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Wrong-depth control: a target whose depth is not the send counter of the tested kernel is ineligible. -/
theorem other_depth_ineligible (budget : Budget) {Value : Type} (filter : RegistrationNativeLorEvents.Filter Value)
    (τ : Target budget) (value : Value × RegistrationNativeLedger.State) (trace : Trace) (h : History source KemSK)
    (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) configuration created credential)
    (head : trace.2.head? = some snapshot) (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
    (current : ratchet.concrete.ConcreteRatchetKernel)
    (chosen : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration created credential snapshot =
      some (origin, current))
    (other : τ.depth.val ≠ current.refined.control.send_sequence.val) :
    eligibleAt (witness configuration created credential budget) filter τ value trace h = false := by
  rw [Bool.eq_false_iff]
  intro eligible
  obtain ⟨snapshot', origin', current', head', chosen', _, depth, _⟩ :=
    eligible_target configuration created credential budget filter τ value trace h eligible
  rw [head] at head'
  cases head'
  rw [chosen] at chosen'
  cases chosen'
  exact other depth

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Wrong-owner control: when a Beacon owner is tested, a target whose KEM creation is not that owner's own KEM handle (for example the creation of another owner) is ineligible. -/
theorem other_owner_ineligible (budget : Budget) {Value : Type} (filter : RegistrationNativeLorEvents.Filter Value)
    (τ : Target budget) (value : Value × RegistrationNativeLedger.State) (trace : Trace) (h : History source KemSK)
    (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) configuration created credential)
    (head : trace.2.head? = some snapshot) (index : Nat) (tested : snapshot.scope.handle = .owner index)
    (other : ((native configuration created credential snapshot).beacons.map RegistrationNativeBeaconFrontend.Owner.kemHandle)[index]? ≠
      some τ.session.2.val) :
    eligibleAt (witness configuration created credential budget) filter τ value trace h = false := by
  rw [Bool.eq_false_iff]
  intro eligible
  obtain ⟨snapshot', _, _, head', _, _, _, owned⟩ := eligible_target configuration created credential budget filter τ value trace h eligible
  rw [head] at head'
  cases head'
  exact other (owned index tested)

end Concrete

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.other_target_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.other_target_ineligible
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.session_token_not_structFresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.session_token_not_structFresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.unlinked_token_structFresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.unlinked_token_structFresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.accept_ordinal_confusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.accept_ordinal_confusion
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.fresh_of_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.fresh_of_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.byte_aliases_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.byte_aliases_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.initial_alias_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.initial_alias_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.lineage_reads_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.lineage_reads_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.secretPayload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.secretPayload
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.further_test_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.further_test_ineligible
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.erased_beacon_read_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.erased_beacon_read_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.consumed_token_read_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.consumed_token_read_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.consumed_disclosure_persists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.consumed_disclosure_persists
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.missing_kernel_read_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.missing_kernel_read_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.retained_skipped_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.retained_skipped_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.live_kem_read_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.live_kem_read_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.retained_token_read_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.retained_token_read_not_fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.eligible_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.eligible_target
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.other_direction_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.other_direction_ineligible
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.other_depth_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.other_depth_ineligible
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.other_owner_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSemanticControls.other_owner_ineligible
