-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient
/-! Nonce reuse of the per-slot CTX challenger yields two nonoverlapping selected demand/seal pairs at one selected full input.

`loggedCompile` is the concrete initial-payload CTX client of `InitialPayloadCtxClient.compile` with the private event log of `LorNonceSessionsChallenger` inside its slot tracker; erasing the log gives back `InitialPayloadCtxClient.compile` exactly (`compile_erases`). Along every supported run, the log splits into one block per typed public callback (or private tracker marker), in callback order, and every block satisfies the per-callback facts of `LorNonceSessionsFrontend.handler_block` (`blocks`).

`repeated` combines this with the challenger invariant (`LorNonceSessionsChallenger.charged`) and the slot invariant (`LorNonceSessionsSlots.slots`): whenever the unfiltered per-slot challenger, started with a clear flag and no used nonce, ends a supported run with its nonce-reuse flag set, its event log decomposes into two nonoverlapping blocks, each containing a material demand whose reply is a hidden reference at the selected slot, immediately followed by a selected seal; both demands have literal full key-schedule input bytes, these bytes are the same, and they are candidate-selected (`Repeated`). The block decomposition carries existential Build tags, but the final log retains neither actual typed callback tags nor session handles. The exported predicate does not tie its tags to the actual callback trace or assert inequality of handles. The statement covers every failure branch of every callback, including failures after the seal, because it is a support statement about the complete adaptive run. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativeRelatedFamily (Message)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (Traces traces_query_bind traces_pure simulate_subset
  log_trace fused_invariant)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (Event frontEvent Good hiddenAt isBuild handler_block)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger (trackedLogged Charged)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots (Slots)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}

/-- Events of the private tracker interface: frontend events, and none for tracker markers. -/
def trackerEvent : (query : (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK).Domain) →
    (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK).Range query → Option (Event n)
  | .inl query, answer => frontEvent query answer
  | .inr _, _ => none

/-- The seal allowance of one typed callback or marker: one for a Build, zero otherwise. -/
def allowance : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain → Nat
  | .inl query => if isBuild query then 1 else 0
  | .inr _ => 0

/-- The per-callback facts of one block of the private log. -/
def BlockOk (selectedSlot : Nat) (block : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain × List (Event n)) : Prop :=
  Good selectedSlot none block.2 ∧ block.2.countP Event.isSeal ≤ allowance block.1

/-- The private log is the concatenation, in callback order, of blocks that each satisfy the per-callback facts. -/
def Blocks (selectedSlot : Nat) (log : List (Event n)) : Prop :=
  ∃ blocks : List (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain × List (Event n)), log = (blocks.map Prod.snd).flatten ∧ ∀ block ∈ blocks, BlockOk selectedSlot block

theorem blocks_nil (selectedSlot : Nat) : Blocks (n := n) selectedSlot [] := ⟨[], rfl, fun _ member => by cases member⟩

private theorem blocks_append (selectedSlot : Nat) (log : List (Event n)) (holds : Blocks selectedSlot log)
    (block : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain × List (Event n)) (ok : BlockOk selectedSlot block) : Blocks selectedSlot (log ++ block.2) := by
  obtain ⟨blocks, rfl, all⟩ := holds
  refine ⟨blocks ++ [block], by simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil], fun member present => ?_⟩
  rcases List.mem_append.mp present with old | new
  · exact all member old
  · rw [List.mem_singleton] at new
    rw [new]
    exact ok

private theorem tracked_grows (close : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)
      (StateT (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
        (OracleComp AdaptiveCtxDynamicKnownKeys.Spec)))
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK).Domain)
    (inner : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × List (Event n)) × Tracker n)
    (result : (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK).Range query ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × List (Event n)) × Tracker n))
    (member : result ∈ support ((trackedLogged close query).run inner)) :
    result.2.1.2 = inner.1.2 ++ (trackerEvent query result.1).toList := by
  cases query with
  | inr active =>
    have unfolded : (trackedLogged close (.inr active)).run inner = pure ((), (inner.1, { inner.2 with active := active })) := rfl
    rw [unfolded, mem_support_pure_iff] at member
    subst member
    exact (List.append_nil _).symm
  | inl query =>
    have unfolded : (trackedLogged close (.inl query)).run inner =
        (fun result => (result.1, ((result.2, inner.1.2 ++ (frontEvent query result.1).toList),
          RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.annotate query result.1 inner.2))) <$>
          (close query).run inner.1.1 := by
      simp only [trackedLogged, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged, StateT.run, Functor.map_map]
    rw [unfolded, support_map] at member
    obtain ⟨middle, _, rfl⟩ := member
    rfl


private theorem hidden_shape (selectedSlot : Nat) (event : Event n) (hidden : hiddenAt selectedSlot event = true) :
    ∃ message reference, event = .demand message (some (.hidden reference)) ∧ reference.slot.val = selectedSlot := by
  rcases event with ⟨message, (_ | (_ | reference))⟩ | _
  · simp only [hiddenAt, Bool.false_eq_true] at hidden
  · simp only [hiddenAt, Bool.false_eq_true] at hidden
  · exact ⟨message, reference, rfl, of_decide_eq_true hidden⟩
  · simp only [hiddenAt, Bool.false_eq_true] at hidden

/-- A good event list with a selected seal contains a hidden demand at the selected slot immediately followed by a selected seal. -/
theorem good_pair (selectedSlot : Nat) (events : List (Event n)) :
    ∀ (previous : Option (Event n)), Good selectedSlot previous events → 1 ≤ events.countP Event.isSeal →
      ∃ message reference input, [Event.demand message (some (.hidden reference)), Event.seal input] <:+: previous.toList ++ events ∧
        reference.slot.val = selectedSlot := by
  induction events with
  | nil => intro _ _ counted; simp only [List.countP_nil, Nat.le_zero, Nat.one_ne_zero] at counted
  | cons event rest ih =>
    intro previous good counted
    by_cases sealed : event.isSeal = true
    · obtain ⟨earlier, rfl, hidden⟩ := good.1 sealed
      obtain ⟨message, reference, rfl, slot⟩ := hidden_shape selectedSlot earlier hidden
      rcases event with _ | input
      · simp only [Event.isSeal, Bool.false_eq_true] at sealed
      · exact ⟨message, reference, input, ⟨[], rest, rfl⟩, slot⟩
    · rw [List.countP_cons] at counted
      simp only [sealed, Bool.false_eq_true, ite_false, Nat.add_zero] at counted
      obtain ⟨message, reference, input, contained, slot⟩ := ih (some event) good.2 counted
      exact ⟨message, reference, input, contained.trans (List.suffix_append _ _).isInfix, slot⟩

private theorem one_block :
    ∀ (blocks : List (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain × List (Event n))),
      1 ≤ ((blocks.map Prod.snd).flatten).countP Event.isSeal →
        ∃ pre block post, blocks = pre ++ block :: post ∧ 1 ≤ block.2.countP Event.isSeal
  | [], counted => by simp only [List.map_nil, List.flatten_nil, List.countP_nil, Nat.le_zero, Nat.one_ne_zero] at counted
  | block :: rest, counted => by
    rw [List.map_cons, List.flatten_cons, List.countP_append] at counted
    by_cases here : 1 ≤ block.2.countP Event.isSeal
    · exact ⟨[], block, rest, rfl, here⟩
    · obtain ⟨pre, found, post, rfl, positive⟩ := one_block rest (by omega)
      exact ⟨block :: pre, found, post, rfl, positive⟩

private theorem two_blocks (selectedSlot : Nat) :
    ∀ (blocks : List (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain × List (Event n))),
      (∀ block ∈ blocks, BlockOk selectedSlot block) → 2 ≤ ((blocks.map Prod.snd).flatten).countP Event.isSeal →
        ∃ pre first mid second post, blocks = pre ++ first :: (mid ++ second :: post) ∧
          1 ≤ first.2.countP Event.isSeal ∧ 1 ≤ second.2.countP Event.isSeal
  | [], _, counted => by simp only [List.map_nil, List.flatten_nil, List.countP_nil, Nat.le_zero, OfNat.ofNat_ne_zero] at counted
  | block :: rest, all, counted => by
    rw [List.map_cons, List.flatten_cons, List.countP_append] at counted
    have bounded : block.2.countP Event.isSeal ≤ 1 := by
      have := (all block (List.mem_cons_self ..)).2
      unfold allowance at this
      split at this
      · split at this <;> omega
      · omega
    by_cases here : 1 ≤ block.2.countP Event.isSeal
    · obtain ⟨mid, second, post, rfl, positive⟩ := one_block rest (by omega)
      exact ⟨[], block, mid, second, post, rfl, here, positive⟩
    · obtain ⟨pre, first, mid, second, post, rfl, one, two⟩ :=
        two_blocks selectedSlot rest (fun other member => all other (List.mem_cons_of_mem _ member)) (by omega)
      exact ⟨block :: pre, first, mid, second, post, rfl, one, two⟩

private theorem build_tag (tag : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain) (positive : 1 ≤ allowance tag) :
    ∃ handle application, tag = .inl (.inr (.build handle application)) := by
  rcases tag with (coin | command) | active
  · simp only [allowance, isBuild, Bool.false_eq_true, ite_false, Nat.le_zero, Nat.one_ne_zero] at positive
  · cases command with
    | build handle application => exact ⟨handle, application, rfl⟩
    | _ => simp only [allowance, isBuild, Bool.false_eq_true, ite_false, Nat.le_zero, Nat.one_ne_zero] at positive
  · simp only [allowance, Nat.le_zero, Nat.one_ne_zero] at positive

/-- Two nonoverlapping selected demand/seal pairs at one candidate-selected full input, with an existential Build-tagged block decomposition. The event log retains no actual typed callback tags or session handles. -/
def Repeated (selectedSlot : Nat) (inputOf : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (log : List (Event n)) : Prop :=
  ∃ (pre mid post : List (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain × List (Event n)))
    (first second : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain × List (Event n)),
    log = ((pre ++ first :: (mid ++ second :: post)).map Prod.snd).flatten ∧
    (∃ handle application, first.1 = .inl (.inr (.build handle application))) ∧
    (∃ handle application, second.1 = .inl (.inr (.build handle application))) ∧
    ∃ firstMessage firstReference firstInput secondMessage secondReference secondInput bytes,
      [Event.demand firstMessage (some (.hidden firstReference)), Event.seal firstInput] <:+: first.2 ∧
      [Event.demand secondMessage (some (.hidden secondReference)), Event.seal secondInput] <:+: second.2 ∧
      firstReference.slot.val = selectedSlot ∧ secondReference.slot.val = selectedSlot ∧
      inputOf firstMessage = some bytes ∧ inputOf secondMessage = some bytes ∧
      RegistrationNativeSelectiveHiddenService.selected inside candidate bytes = true

/-- The private log facts imply the repeated selected Build demand as soon as it holds two selected seals. -/
theorem repeated_of (selectedSlot : Nat) (inputOf : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (keys : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.State n) (log : List (Event n))
    (split : Blocks selectedSlot log) (slots : Slots inputOf inside candidate keys log) (two : 2 ≤ log.countP Event.isSeal) :
    Repeated selectedSlot inputOf inside candidate log := by
  obtain ⟨blocks, rfl, all⟩ := split
  obtain ⟨pre, first, mid, second, post, rfl, one, other⟩ := two_blocks selectedSlot blocks all two
  have firstOk := all first (by simp)
  have secondOk := all second (by simp)
  obtain ⟨m₁, r₁, i₁, infix₁, slot₁⟩ := good_pair selectedSlot first.2 none firstOk.1 one
  obtain ⟨m₂, r₂, i₂, infix₂, slot₂⟩ := good_pair selectedSlot second.2 none secondOk.1 other
  have member₁ : Event.demand m₁ (some (.hidden r₁)) ∈
      ((pre ++ first :: (mid ++ second :: post)).map Prod.snd).flatten :=
    List.mem_flatten.mpr ⟨first.2, List.mem_map.mpr ⟨first, by simp, rfl⟩, infix₁.subset (by simp)⟩
  have member₂ : Event.demand m₂ (some (.hidden r₂)) ∈
      ((pre ++ first :: (mid ++ second :: post)).map Prod.snd).flatten :=
    List.mem_flatten.mpr ⟨second.2, List.mem_map.mpr ⟨second, by simp, rfl⟩, infix₂.subset (by simp)⟩
  obtain ⟨bytes, input₁, input₂, chosen⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.same_bytes slots m₁ m₂
    r₁ r₂ member₁ member₂ (Fin.ext (slot₁.trans slot₂.symm))
  exact ⟨pre, mid, post, first, second, rfl, build_tag first.1 (Nat.le_trans one firstOk.2),
    build_tag second.1 (Nat.le_trans other secondOk.2), m₁, r₁, i₁, m₂, r₂, i₂, bytes, infix₁, infix₂, slot₁, slot₂, input₁, input₂, chosen⟩

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)

/-- Every typed callback or marker appends one block satisfying the per-callback facts. -/
theorem block_step (query : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain) (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (inner : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × List (Event n)) × Tracker n)
    (holds : Blocks selectedSlot inner.1.2)
    (result : (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Range query × RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × List (Event n)) × Tracker n))
    (member : result ∈ support ((simulateQ (trackedLogged (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces))
      ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) query).run frontBefore)).run inner)) :
    Blocks selectedSlot result.2.1.2 := by
  obtain ⟨w, traced, _, appended⟩ := log_trace trackerEvent (trackedLogged (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)) (fun state => state.1.2)
    (fun query state result member => tracked_grows _ query state result member) _ inner result member
  rw [appended]
  apply blocks_append selectedSlot _ holds (query, w.2)
  cases query with
  | inl typed =>
    have lowered : w ∈ Traces frontEvent ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder typed).run frontBefore) :=
      simulate_subset frontEvent trackerEvent RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
        (fun query y member => by
          rw [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward,
            RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.traces_query] at member
          exact congrArg Prod.snd member) _ w traced
    exact handler_block view failure allocation erased helper sign writer selectedSlot knownKeys placeholder setup checks wire source
      selectedOwner selectedAccept (setup.dh.publicKey scalar) reserveRegistration reservePeer reserveFrame typed frontBefore w lowered
  | inr active =>
    have marker : (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) (.inr active)).run frontBefore =
        (((RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK).query (.inr active) :
          OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK) Unit) >>= fun _ =>
          pure ((), frontBefore)) := rfl
    rw [marker, traces_query_bind] at traced
    obtain ⟨_, later, inner', rfl⟩ := traced
    rw [traces_pure] at inner'
    subst inner'
    exact ⟨trivial, Nat.le_refl _⟩

/-- Along every supported run of any typed program, the private log splits into per-callback blocks. -/
theorem blocks {X : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed X) (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (inner : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × List (Event n)) × Tracker n)
    (holds : Blocks selectedSlot inner.1.2) :
    ∀ result ∈ support ((simulateQ (trackedLogged (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces))
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work frontBefore)).run inner),
      Blocks selectedSlot result.2.1.2 :=
  fused_invariant (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder)) (trackedLogged (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces))
    (fun _ state => Blocks selectedSlot state.1.2)
    (fun query frontState state invariant result member =>
      block_step setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query frontState
        state invariant result member) work frontBefore inner holds

variable (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (monitor : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor)
    (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)

/-- The concrete initial-payload CTX client with the private event log inside its slot tracker. -/
noncomputable def loggedCompile (tracker : Tracker n := {}) :=
  (simulateQ (trackedLogged (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces))
    (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder)
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile setup.source.crypto wire serverKeyId bounds
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work monitor)) frontBefore)).run
    ((closeBefore, ([] : List (Event n))), tracker)

/-- Erasing the private log gives exactly the concrete initial-payload CTX client, with every frontend, closure and tracker coordinate. -/
theorem compile_erases (tracker : Tracker n) :
    Prod.map id (fun state => (state.1.1, state.2)) <$>
        loggedCompile setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure
          allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds bit
          work monitor frontBefore closeBefore tracker =
      RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar candidate
        provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor frontBefore closeBefore tracker :=
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.tracked_erases _ _ closeBefore [] tracker

/-- From a clear challenger, a supported unfiltered run of the logged client that sets the nonce-reuse flag has a repeated selected Build demand in its private log. -/
theorem repeated (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey) (tracker : Tracker n)
    (initialKeys : Slots (RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar)
      (RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))) candidate closeBefore.1.keys [])
    (state : RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State) (clear : state.2 = false)
    (fresh : state.1.selected.1.usedNonces = [])
    (result) (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key)
      (loggedCompile setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds bit
        work monitor frontBefore closeBefore tracker)).run state))
    (bad : result.2.2 = true) :
    Repeated selectedSlot (RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar)
      (RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))) candidate result.1.2.1.2 := by
  have initial : Charged ([] : List (Event n)) state := by
    unfold Charged
    refine ⟨fun raised => ?_, fun nonempty => (nonempty fresh).elim⟩
    rw [clear] at raised
    cases raised
  have charged := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.charged setup codec route wire sign seed
    scalar candidate provider nonces decode crypto key _ ((closeBefore, []), tracker) state initial result supported
  have inner : result.1 ∈ support (loggedCompile setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner
      selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
      serverKeyId bounds bit work monitor frontBefore closeBefore tracker) :=
    support_simulateQ_run'_subset (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered decode crypto key) _ state
      (by rw [StateT.run'_eq, support_map]; exact ⟨result, supported, rfl⟩)
  have split := blocks setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure
    allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder _ frontBefore
    ((closeBefore, []), tracker) (blocks_nil selectedSlot) result.1 inner
  have slotted := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.slots setup codec route wire sign seed scalar
    candidate provider nonces _ ((closeBefore, []), tracker) initialKeys result.1 inner
  exact repeated_of selectedSlot _ _ candidate _ _ split slotted (charged.1 bad)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.trackerEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.trackerEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.BlockOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.BlockOk

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.Blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.Blocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.blocks_nil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.blocks_nil

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.good_pair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.good_pair

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.Repeated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.Repeated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.repeated_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.repeated_of

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.block_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.block_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.blocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.loggedCompile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.loggedCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.compile_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.compile_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.repeated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.repeated
