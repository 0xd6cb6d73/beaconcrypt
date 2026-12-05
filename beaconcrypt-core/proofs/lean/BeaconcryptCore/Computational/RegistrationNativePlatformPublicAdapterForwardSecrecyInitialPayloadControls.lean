-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayload
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes
/-! Controls and non-vacuity for the initial-payload forward-secrecy endpoint `ForwardSecrecy.initial_payload_lor` (F-WP47).

Event controls. The endpoint games decide `LiveFsInitialEvents.eligible` and `eligibleCorrect` on the outcome of the actual initialized run. If the run's read history contains a read that returned the challenged Beacon's KEM secret, or the root or root input of the linked Server token, or any byte value equal to one of the four blocked values (the session root, the two initial chain halves and the sequence-one message key `first(initialFirst)`), then both events are false (`kem_read_ineligible`, `token_read_ineligible`, `blocked_read_ineligible`). Such reads can only return a value before the completion boundary, which erases these fields; a rejected read changes nothing. The read interface has no field that carries application plaintext: every read reply is key material, and the public Finish reply of the initial interface is the same success bit for any two plaintexts (`finish_plaintext_hidden`). Positively, at the S-FIX7/F-WP37b fixture primitives the Server's send chain after the first Server-to-Beacon message, `next(initialFirst)`, is not blocked for any root, so a post-boundary read of that chain keeps initial freshness exactly (`next_chain_read_fresh`, `next_chain_read_eligible`).

Non-vacuity (decision O1). A theorem whose assumptions can never hold at once would say nothing. The endpoint quantifies over a platform model `configuration`, constructor leaves `objects`, a key-derivation source, a KEM and an adversary, and assumes full source correctness, functional decapsulation and the live-read budget. All of them hold together on the existing live-disclosure control family for an arbitrary HMAC function `hmac`: its complete platform configuration `LiveDisclosureControlConfiguration.configuration hmac` (every platform law of `Configuration` is proved there), its standard-library constructor leaves `LiveDisclosureControlStartup.objects` (every leaf law proved there), its key-derivation source (`LiveDisclosureControlCrypto.full_correct`) and the constant control KEM, whose decapsulation is a pure function (`PqxdhHypothesisWitness.toyFunctional`). The control adversary makes one live read and no public query, so it respects every public budget and the read cap one. `control_lor` is the endpoint's pair conclusion at this setup, and `control_lor_with_resources` the resource version, whose cost premises all hold with the cap zero because the control generator, signer, KEM and reservations are deterministic. The remaining arguments (HMAC function, Beacon count, identity index, identifier, budget, guess, CTX forgery fallback) are plain data. The primitives are deliberately insecure: nothing here asserts a small advantage or a positive eligibility mass. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls

/-! ### Event controls -/

section events
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History Request Secret note RecordOwner)
open RegistrationNativePlatformPublicAdapterLiveFsInitialEvents (Witness Output InitialFresh eligible eligibleCorrect witness
  history eligible_iff witness_blocked)
open RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness (recordValues)
open RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource (initialBlocks)
open RawCtxSourceChainHandles (Chain chainOf)
open ratchet (RatchetChain)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes (fixtureSource word lead lead_word root_chain
  initialFirst_word initialSecond_word next_word first_word)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P Value : Type} {source : RegistrationNativeMldsa.Source}

omit material platform ed in
/-- Later-chain control in the initial vocabulary: a current send or receive chain read keeps initial freshness exactly when its bytes are not one of the witness's blocked values. -/
theorem later_chain_initialFresh {budget : PqxdhDeploymentInterface.Budget} (w : Witness budget) (h : History source KemSK)
    (owner : RecordOwner) (request : Request) (chain : request = .sendChain owner ∨ request = .receiveChain owner)
    (value : RatchetChain) :
    InitialFresh w (note request (some (.chain value)) h) ↔ InitialFresh w h ∧ value ∉ w.blocked :=
  RegistrationNativePlatformPublicAdapterLiveFsEventControls.later_chain_fresh
    ⟨⟨w.session, .serverToBeacon, ⟨0, by unfold RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound; omega⟩⟩,
      w.owner, [w.token], w.blocked⟩ h owner request chain value

omit material platform ed in
/-- A history entry that returned a value at the challenged Beacon's KEM address breaks initial freshness, wherever it sits in the history. -/
theorem kem_entry_not_fresh {budget : PqxdhDeploymentInterface.Budget} (w : Witness budget) (h : History source KemSK)
    (entry : Nat × Request × Option (Secret source KemSK)) (present : entry ∈ h.observations)
    (address : entry.2.1 = .beacon w.owner .kem) (returned : entry.2.2.isSome = true) : ¬ InitialFresh w h := by
  intro fresh
  exact (fresh.1 entry present returned).1 address

omit material platform ed in
/-- A history entry that returned a value at the linked Server token's root or root-input address breaks initial freshness. -/
theorem token_entry_not_fresh {budget : PqxdhDeploymentInterface.Budget} (w : Witness budget) (h : History source KemSK)
    (entry : Nat × Request × Option (Secret source KemSK)) (present : entry ∈ h.observations)
    (address : entry.2.1 = .tokenRoot w.token ∨ entry.2.1 = .tokenInput w.token) (returned : entry.2.2.isSome = true) :
    ¬ InitialFresh w h := by
  intro fresh
  have allowed := (fresh.1 entry present returned).2 w.token (List.mem_singleton_self _)
  rcases address with same | same
  · exact allowed.1 same
  · exact allowed.2 same

omit material platform ed in
/-- A history entry whose reply carries a blocked byte value breaks initial freshness, whatever address produced it. -/
theorem blocked_entry_not_fresh {budget : PqxdhDeploymentInterface.Budget} (w : Witness budget) (h : History source KemSK)
    (entry : Nat × Request × Option (Secret source KemSK)) (present : entry ∈ h.observations) (value : RatchetChain)
    (inReply : value ∈ recordValues entry.2.2) (blocked : value ∈ w.blocked) : ¬ InitialFresh w h := by
  intro fresh
  refine fresh.2 value blocked ?_
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known, List.nil_append, List.mem_flatMap]
  exact ⟨entry, present, inReply⟩

variable (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
  (budget : PqxdhDeploymentInterface.Budget)

/-- A run whose witness is not initially fresh is ineligible, and every guess on it loses. -/
theorem ineligible_of_stale (output : Output n source KemSK R P Value) (w : Witness budget)
    (found : witness crypto wire budget output = some w) (stale : ¬ InitialFresh w (history output)) :
    eligible crypto wire budget output = false ∧
      ∀ (guess : Value → Bool) (bit : Bool), eligibleCorrect crypto wire budget guess bit output = false := by
  have ineligible : eligible crypto wire budget output = false := by
    rw [Bool.eq_false_iff]
    intro held
    obtain ⟨-, other, foundOther, fresh⟩ := (eligible_iff crypto wire budget output).mp held
    rw [found] at foundOther
    obtain rfl := Option.some.inj foundOther
    exact stale fresh
  refine ⟨ineligible, fun guess bit => ?_⟩
  simp [eligibleCorrect, ineligible]

/-- Pre-boundary KEM control on the endpoint events: if the run's read history contains a read that returned the challenged Beacon's KEM secret, the run is ineligible and every guess loses. -/
theorem kem_read_ineligible (output : Output n source KemSK R P Value) (w : Witness budget)
    (found : witness crypto wire budget output = some w) (entry : Nat × Request × Option (Secret source KemSK))
    (present : entry ∈ (history output).observations) (address : entry.2.1 = .beacon w.owner .kem)
    (returned : entry.2.2.isSome = true) :
    eligible crypto wire budget output = false ∧
      ∀ (guess : Value → Bool) (bit : Bool), eligibleCorrect crypto wire budget guess bit output = false :=
  ineligible_of_stale crypto wire budget output w found (kem_entry_not_fresh w _ entry present address returned)

/-- Pre-boundary token control on the endpoint events: a read that returned the linked Server token's root or root input makes the run ineligible. -/
theorem token_read_ineligible (output : Output n source KemSK R P Value) (w : Witness budget)
    (found : witness crypto wire budget output = some w) (entry : Nat × Request × Option (Secret source KemSK))
    (present : entry ∈ (history output).observations)
    (address : entry.2.1 = .tokenRoot w.token ∨ entry.2.1 = .tokenInput w.token) (returned : entry.2.2.isSome = true) :
    eligible crypto wire budget output = false ∧
      ∀ (guess : Value → Bool) (bit : Bool), eligibleCorrect crypto wire budget guess bit output = false :=
  ineligible_of_stale crypto wire budget output w found (token_entry_not_fresh w _ entry present address returned)

/-- Initial-key control on the endpoint events: a read whose reply carries the session root, either initial chain half or the sequence-one message key of the challenged session (in any form and from any address) makes the run ineligible. -/
theorem blocked_read_ineligible (output : Output n source KemSK R P Value) (w : Witness budget)
    (found : witness crypto wire budget output = some w) (entry : Nat × Request × Option (Secret source KemSK))
    (present : entry ∈ (history output).observations) (value : RatchetChain) (inReply : value ∈ recordValues entry.2.2)
    (blocked : value ∈ initialBlocks crypto w.root) :
    eligible crypto wire budget output = false ∧
      ∀ (guess : Value → Bool) (bit : Bool), eligibleCorrect crypto wire budget guess bit output = false := by
  refine ineligible_of_stale crypto wire budget output w found (blocked_entry_not_fresh w _ entry present value inReply ?_)
  rw [witness_blocked crypto wire budget output w found]
  exact blocked

omit material platform ed in
/-- The exact four blocked values: the root, the two initial halves and the sequence-one message key `first(initialFirst)`. -/
theorem initial_blocks_four (root : RatchetChain) :
    initialBlocks crypto root =
      [root, chainOf crypto id (.initialFirst (.root root)), chainOf crypto id (.initialSecond (.root root)),
        chainOf crypto id (.first (.initialFirst (.root root)))] := rfl

omit material platform ed in
private theorem word_ne {left right : UInt8} (different : left.toNat ≠ right.toNat) : word left ≠ word right :=
  fun same => different (by rw [← lead_word left, same, lead_word])

omit material platform ed in
private theorem word_ne_root {root : RatchetChain} {byte : UInt8} (different : byte.toNat ≠ (lead root).toNat) :
    word byte ≠ root :=
  fun same => different (by rw [← same, lead_word])

omit material platform ed in
/-- At the fixture primitives the Server's send chain after the first Server-to-Beacon message, `next(initialFirst)`, is none of the four blocked values, for every root. -/
theorem next_chain_not_blocked (root : RatchetChain) :
    chainOf fixtureSource id (.next (.initialFirst (.root root))) ∉ initialBlocks fixtureSource root := by
  have bound := (lead root).toNat_lt
  rw [initial_blocks_four]
  simp only [next_word, first_word, initialFirst_word, initialSecond_word, root_chain, lead_word, List.mem_cons,
    List.not_mem_nil, or_false, not_or]
  refine ⟨word_ne_root ?_, word_ne ?_, word_ne ?_, word_ne ?_⟩ <;> simp [UInt8.toNat_add] <;> omega

omit material platform ed in
/-- Positive post-boundary chain read at the fixture primitives: for a witness that blocks exactly the initial values of its root, a send-chain read returning `next(initialFirst)` keeps initial freshness unchanged. -/
theorem next_chain_read_fresh {budget : PqxdhDeploymentInterface.Budget} (w : Witness budget)
    (covers : w.blocked = initialBlocks fixtureSource w.root) (h : History source KemSK) (owner : RecordOwner) :
    InitialFresh w (note (.sendChain owner) (some (.chain (chainOf fixtureSource id (.next (.initialFirst (.root w.root)))))) h) ↔
      InitialFresh w h := by
  rw [later_chain_initialFresh w h owner _ (Or.inl rfl), covers]
  exact and_iff_left (next_chain_not_blocked w.root)

/-- The same positive control on the endpoint's witness: for every run outcome at the fixture primitives with a witness, appending a post-boundary send-chain read of `next(initialFirst)` to its read history keeps initial freshness exactly. -/
theorem next_chain_read_eligible (output : Output n source KemSK R P Value) (w : Witness budget)
    (found : witness fixtureSource wire budget output = some w) (owner : RecordOwner) :
    InitialFresh w (note (.sendChain owner)
        (some (.chain (chainOf fixtureSource id (.next (.initialFirst (.root w.root)))))) (history output)) ↔
      InitialFresh w (history output) :=
  next_chain_read_fresh w (witness_blocked fixtureSource wire budget output w found) (history output) owner

omit material platform ed in
/-- No read field exposes the Finish plaintext: every live-read reply is key material (identity seed, ML-DSA key, DH scalar, KEM secret, chain, message material or root input; there is no plaintext, store, journal or RNG reply), and the public Finish reply of the initial-payload interface is the same success bit for any two plaintexts. -/
theorem finish_plaintext_hidden (secret : Secret source KemSK) (owner : Nat) (raw : Aeneas.Std.Slice Aeneas.Std.U8)
    (left right : Pqxdh.Bytes) :
    ((∃ seed, secret = .identity seed) ∨ (∃ key, secret = .mldsa key) ∨ (∃ scalar, secret = .dh scalar) ∨
      (∃ key, secret = .kem key) ∨ (∃ chain, secret = .chain chain) ∨ (∃ value, secret = .material value) ∨
      (∃ input, secret = .rootInput input)) ∧
    RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project (.inr (.finish owner raw)) (some left) =
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project (.inr (.finish owner raw)) (some right) := by
  refine ⟨?_, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.finish_private owner raw left right⟩
  cases secret <;> simp

end events

/-! ### Non-vacuity on the live-disclosure control setup (O1) -/

section instance_
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (material platform allocator ed)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (cryptography localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalCrypto originalLocal originalGenerators)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (beaconStandard serverStandard objects)
open RegistrationNativePlatformPublicAdapterForwardSecrecy (initialGuessingGame initialEligibleGame initialTargetLoss)
open RegistrationNativePlatformPublicAdapterLiveFsInitialEvents (LiveRespects publicKind)
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
attribute [local instance] material platform allocator ed sealing originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback beaconStandard serverStandard

local notation "controlSource" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "controlConfiguration" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration

/-- The control adversary: one live read of the first Beacon's current send chain, then the answer `true`; no public query. -/
noncomputable def controlAdversary (_ : RegistrationNativeExperiment.Public) :
    OracleComp (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Spec (source := controlSource) (KemSK := Unit)) Bool := do
  let _ ← (RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Spec (source := controlSource) (KemSK := Unit)).query
    (.inr (.sendChain (.beacon 0)))
  pure true

/-- The control adversary respects every public budget (it makes no public query) and the live-read cap one. -/
theorem control_respects (budget : PqxdhDeploymentInterface.Budget) (publication : RegistrationNativeExperiment.Public) :
    LiveRespects (source := controlSource) (KemSK := Unit) budget 1 (controlAdversary publication) := by
  refine ⟨fun kind => ?_, ?_⟩ <;> simp [controlAdversary, publicKind]

variable (hmac : HmacSha512) (n : Nat) (identityIndex : Nat) (identifier : U64)
  (budget : PqxdhDeploymentInterface.Budget) (guess : RegistrationNativeExperiment.Public → Bool → Bool)
  (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)

/-- The exact pair conclusion of `initial_payload_lor` at the control setup: configuration `controlConfiguration hmac`, caller RNG and persistent state `()`, the control adversary and read cap one. -/
def ControlPair : Prop :=
  letI := cryptography hmac
  letI := localOperations hmac
  letI := originalCrypto hmac
  letI := originalLocal hmac
  (𝒟[(initialGuessingGame (n := n) (controlConfiguration hmac) identityIndex identifier () budget controlAdversary guess).run' ()]
      {true} ≤
    2⁻¹ * 𝒟[(initialEligibleGame (n := n) (controlConfiguration hmac) identityIndex identifier () budget controlAdversary).run' ()]
      {true} +
    ∑ target, initialTargetLoss (n := n) (controlConfiguration hmac) identityIndex identifier () () budget controlAdversary guess
      fallback target true 1 +
    2⁻¹ * ∑ target, initialTargetLoss (n := n) (controlConfiguration hmac) identityIndex identifier () () budget controlAdversary
      guess fallback target false 1) ∧
  (2⁻¹ * 𝒟[(initialEligibleGame (n := n) (controlConfiguration hmac) identityIndex identifier () budget controlAdversary).run' ()]
      {true} ≤
    𝒟[(initialGuessingGame (n := n) (controlConfiguration hmac) identityIndex identifier () budget controlAdversary guess).run' ()]
      {true} +
    ∑ target, initialTargetLoss (n := n) (controlConfiguration hmac) identityIndex identifier () () budget controlAdversary guess
      fallback target true 1 +
    2⁻¹ * ∑ target, initialTargetLoss (n := n) (controlConfiguration hmac) identityIndex identifier () () budget controlAdversary
      guess fallback target false 1)

/-- O1 non-vacuity, pair form: `initial_payload_lor` applies on the control setup with every premise discharged (full configuration, constructor leaves, full source correctness, functional decapsulation, live-read budget). -/
theorem control_lor : ControlPair hmac n identityIndex identifier budget guess fallback := by
  let _ := cryptography hmac
  let _ := localOperations hmac
  let _ := originalCrypto hmac
  let _ := originalLocal hmac
  exact RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor (n := n) (controlConfiguration hmac) objects
    identityIndex identifier () () budget controlAdversary guess fallback
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.full_correct hmac)
    PqxdhHypothesisWitness.toyFunctional 1 (control_respects budget)

/-- The zero external caps: the control reservations make no oracle query. -/
def zeroCaps : RegistrationNativePlatformPublicExternalCaps.Caps := ⟨0, 0, 0, 0⟩

/-- O1 non-vacuity, resource form: `initial_payload_lor_with_resources` applies on the control setup; every cost premise holds with the cap zero (deterministic generator, signer, KEM and reservations, and `allocateJoin` equal to `reserveFrame`). -/
theorem control_lor_with_resources :
    ControlPair hmac n identityIndex identifier budget guess fallback ∧
      letI := cryptography hmac
      letI := localOperations hmac
      letI := originalCrypto hmac
      letI := originalLocal hmac
      ∀ (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool),
        RegistrationNativePlatformPublicAdapterLiveFsInitialResources.InitialResources (n := n) (controlConfiguration hmac)
          controlAdversary guess () identityIndex identifier () target winning 1 0 0 0 0 zeroCaps := by
  let _ := cryptography hmac
  let _ := localOperations hmac
  let _ := originalCrypto hmac
  let _ := originalLocal hmac
  exact RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor_with_resources (n := n)
    (controlConfiguration hmac) objects identityIndex identifier () () budget controlAdversary guess fallback
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.full_correct hmac)
    PqxdhHypothesisWitness.toyFunctional 1 (control_respects budget)
    0 (by simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source])
    zeroCaps (fun _ _ => rfl) 0 0 0
    (fun _ _ => by simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source])
    (by simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup,
      PqxdhHypothesisWitness.toyKem])
    (fun _ => by simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup,
      PqxdhHypothesisWitness.toyKem])
    (fun _ => by simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration])
    (fun _ => by simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration])
    (fun _ _ => by simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration])
    (fun _ _ => by simp [OracleComp.IsTotalQueryBound, RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration])

end instance_

/-! ### Value guards: the instances use the actual endpoint and the control premises -/

#guard_full_output_values control_lor includes [
  RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor,
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration,
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.objects,
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.full_correct,
  PqxdhHypothesisWitness.toyFunctional, control_respects]

#guard_full_output_values control_lor_with_resources includes [
  RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor_with_resources,
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration,
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.objects,
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.full_correct,
  PqxdhHypothesisWitness.toyFunctional, control_respects, zeroCaps]

#guard_full_output_values blocked_read_ineligible includes [
  RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.eligible_iff,
  RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.witness_blocked]

-- dependency guards

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.later_chain_initialFresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.later_chain_initialFresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.kem_entry_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.kem_entry_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.token_entry_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.token_entry_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.blocked_entry_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.blocked_entry_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.ineligible_of_stale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.ineligible_of_stale

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.kem_read_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.kem_read_ineligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.token_read_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.token_read_ineligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.blocked_read_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.blocked_read_ineligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.initial_blocks_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.initial_blocks_four

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.next_chain_not_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.next_chain_not_blocked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.next_chain_read_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.next_chain_read_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.next_chain_read_eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.next_chain_read_eligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.finish_plaintext_hidden' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.finish_plaintext_hidden

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.controlAdversary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.controlAdversary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.control_respects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.control_respects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.ControlPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.ControlPair

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.control_lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.control_lor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.zeroCaps' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.zeroCaps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.control_lor_with_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls.control_lor_with_resources

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadControls
