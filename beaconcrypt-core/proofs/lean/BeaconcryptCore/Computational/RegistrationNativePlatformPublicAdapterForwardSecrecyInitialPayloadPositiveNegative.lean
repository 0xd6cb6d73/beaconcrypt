-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSourceRows
/-! The negative run-level controls for the initial-payload endpoint (F-WP47b, handoff items H2 and H6).

The two negative adversaries run the honest registration and the challenge exactly as the positive adversary does, but read, right after Accept and so before the challenge, either the KEM secret of the first Beacon or the root of the accepted session's Server token. On every supported run of the endpoint's maintained clock model that read returns a value: the token read returns the root of the Server token that Accept stored for session 0, and the KEM read returns the private KEM row of the pending Beacon 0. The read stays in the read history to the end of the run. Whenever the endpoint's deterministic decoder finds a witness on the final state, its token is session 0 (the decoded Build is on the clock's session, which the challenge fixed to 0) and its owner is Beacon 0 (the decoded owner names an actual Beacon of the frozen pre-Build carrier, which has at most one Beacon). So the read hits the witness's own token or KEM address and the decision is `false`, by the F-WP47 event controls. Through the model bridge the endpoint eligibility game outputs `true` with probability zero for both adversaries. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (material platform allocator ed credential)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (cryptography localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalCrypto originalLocal originalGenerators)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (beaconStandard serverStandard objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureTag fixtureHmac)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture (Packet Ready controlBudget)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel (State start modelRun modelDecision)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix (nativeOf)
attribute [local instance] material platform allocator ed sealing originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback beaconStandard serverStandard

private noncomputable abbrev cryptoI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
private noncomputable abbrev localI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
private noncomputable abbrev originalCryptoI :
    AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
private noncomputable abbrev originalLocalI :
    AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
attribute [local instance] cryptoI localI originalCryptoI originalLocalI
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept

local notation "controlConfiguration" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

variable {n : Nat}

/-- The run of a client with one early read: the read entry on the post-Accept native state is in the final read history, the final clock is the challenge clock on session 0 and the final frozen carrier is the carrier the challenge froze. -/
theorem early_read_run (early : Nat → Option RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (early0 : early 0 = some request)
    (bit : Bool) (packet : Packet (n := n))
    (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) (result : Bool × State ready)
    (supported : result ∈ support (modelRun
      (RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client early none)
      bit packet ready returned)) :
    ∃ accepted : State ready,
      RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.Registered accepted ∧
      RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.Pending accepted ∧
      (accepted.1.2.1.position, request, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read ready.initial.created
        ready.initial.credential request (nativeOf accepted)) ∈ result.2.1.2.1.observations ∧
      (∃ position ordinal length, result.2.2 = some ⟨position, ordinal, 0, length⟩) ∧
      result.2.1.1.2.2 = some accepted.1.1.1 := by
  obtain ⟨owned, accepted, between, challenged, registered, pending, base, clock, history, challengeCall, tail⟩ :=
    RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.client_run _ _ bit packet ready returned result supported
  obtain ⟨later, frozen, kept⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.tail_later
    ready bit none _ _ _ tail
  have registeredCopy := registered
  obtain ⟨⟨token, live, pinned, binding⟩, counter, matching, ⟨selected, found, vacant⟩, chosen, -, empty⟩ := registeredCopy
  have native : nativeOf between = nativeOf accepted := congrArg (fun current => current.1.1.1.1.1) base
  have chosenBetween : between.1.1.2.1.selected = none := by
    rw [congrArg (fun current => current.2.1) base]
    exact chosen
  obtain ⟨-, -, frozenSet, clockSet, observed, -⟩ :=
    RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.challenge_reg ready bit between owned token
      (by rw [native]; exact live) (by rw [native]; exact pinned) (by rw [native]; exact binding) (by rw [native]; exact counter)
      (by rw [native]; exact matching) selected (by rw [native]; exact found) vacant chosenBetween challenged challengeCall
  refine ⟨accepted, registered, pending, kept _ ?_, ⟨_, _, _, later.trans clockSet⟩, ?_⟩
  · rw [observed]
    rw [early0] at history
    simp only [Option.elim] at history
    rw [history]
    simp [RegistrationNativePlatformPublicAdapterLiveDisclosure.note, empty]
  · rw [frozen, frozenSet]
    exact congrArg (fun current => some current.1) base


/-- On every supported run of the token-negative adversary the model decision is `false`: a decoded witness has token 0, whose root the early read returned. -/
theorem token_decision (bit : Bool) (packet : Packet (n := n)) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Bool × State ready)
    (supported : result ∈ support (modelRun RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.tokenAdversary
      bit packet ready returned)) :
    modelDecision ready controlBudget result.2 = false := by
  obtain ⟨accepted, ⟨⟨token, live, -, -⟩, -⟩, -, present, ⟨position, ordinal, length, clockSet⟩, -⟩ :=
    early_read_run _ (.tokenRoot 0) rfl bit packet ready returned result supported
  have value : (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read ready.initial.created ready.initial.credential
      (.tokenRoot 0) (nativeOf accepted)).isSome = true := by
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, live, Option.join_some, Option.map_some,
      Option.isSome_some]
  cases decided : modelDecision ready controlBudget result.2 with
  | false => rfl
  | true =>
    have copy := decided
    simp only [modelDecision, Bool.and_eq_true, decide_eq_true_eq] at copy
    obtain ⟨-, w, found, -⟩ := copy
    obtain ⟨decoded⟩ := RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode_receipt _ _ _ _ _ _ w found
    have marked := Option.some.inj (decoded.timed.symm.trans clockSet)
    have zero : w.token = 0 := by rw [decoded.session, ← decoded.clockSession, marked]
    exact decided.symm.trans (RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.decision_false_of_token
      ready controlBudget result.2 w found _ present (Or.inl (by rw [zero])) value)

/-- On every supported run of the KEM-negative adversary the model decision is `false`: a decoded witness names Beacon 0, whose KEM row the early read returned. -/
theorem kem_decision (bit : Bool) (packet : Packet (n := n)) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Bool × State ready)
    (supported : result ∈ support (modelRun RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.kemAdversary
      bit packet ready returned)) :
    modelDecision ready controlBudget result.2 = false := by
  obtain ⟨accepted, -, ⟨single, pendingOwner, initial, oneTime, pendingAt, phase⟩, present, -, frozenSet⟩ :=
    early_read_run _ (.beacon 0 .kem) rfl bit packet ready returned result supported
  cases decided : modelDecision ready controlBudget result.2 with
  | false => rfl
  | true =>
    have copy := decided
    simp only [modelDecision, Bool.and_eq_true, decide_eq_true_eq] at copy
    obtain ⟨-, w, found, -⟩ := copy
    obtain ⟨clock, frozen, payload, owner, pair, publicKey, -, frozenAt, ownerAt, handle, -, row, -⟩ :=
      RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_decoded_row (called := supported) (found := found)
    obtain rfl := Option.some.inj (frozenAt.symm.trans frozenSet)
    have bound := (List.getElem?_eq_some_iff.mp ownerAt).1
    have zero : w.owner = 0 := by
      change w.owner < (nativeOf accepted).beacons.length at bound
      omega
    rw [zero] at ownerAt handle row
    have same : owner = pendingOwner := Option.some.inj (ownerAt.symm.trans pendingAt)
    subst same
    have pool := RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.physical_pool (before := accepted.1.1.1)
    rw [pool] at row
    have value : (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read ready.initial.created ready.initial.credential
        (.beacon 0 .kem) (nativeOf accepted)).isSome = true := by
      change (((nativeOf accepted).beacons[0]?).bind fun current =>
        RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret (nativeOf accepted).pool .kem current).isSome = true
      rw [pendingAt]
      change (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret (nativeOf accepted).pool .kem
        owner).isSome = true
      unfold RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret
      rw [phase]
      change (((nativeOf accepted).pool.keys[owner.kemHandle]?).map _).isSome = true
      rw [handle]
      change (((accepted.1.1.1).1.1.1.1.pool.keys[0]?).map _).isSome = true
      rw [row]
      rfl
    exact decided.symm.trans (RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.decision_false_of_kem
      ready controlBudget result.2 w found _ present (by rw [zero]) value)


/-- Token-negative control: the endpoint eligibility game on the control setup never outputs `true` for the adversary that reads the accepted session's Server token root before the challenge. -/
theorem token_read_zero :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    𝒟[(RegistrationNativePlatformPublicAdapterForwardSecrecy.initialEligibleGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 ()
      controlBudget RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.tokenAdversary).run' ()] {true} = 0 :=
  RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.eligible_zero_of_model _ controlBudget token_decision

/-- KEM-negative control: the endpoint eligibility game on the control setup never outputs `true` for the adversary that reads the first Beacon's KEM secret before the challenge. -/
theorem kem_read_zero :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    𝒟[(RegistrationNativePlatformPublicAdapterForwardSecrecy.initialEligibleGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 ()
      controlBudget RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.kemAdversary).run' ()] {true} = 0 :=
  RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.eligible_zero_of_model _ controlBudget kem_decision

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative

-- dependency guards

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative.early_read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative.early_read_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative.token_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative.token_decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative.kem_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative.kem_decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative.token_read_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative.token_read_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative.kem_read_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative.kem_read_zero
