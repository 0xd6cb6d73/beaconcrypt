-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution
/-! Run-level non-vacuity controls of the endpoint theorem `initial_payload_lor` (F-WP47b): the late read (handoff item P3), the run-level positive control and the export of the positive and negative controls.

The positive adversary registers honestly, challenges session 0 with the same one-byte application on both sides, finishes Beacon 0 and then reads the send chain of Server peer 1. `eligible_positive` proves that the endpoint's eligibility game outputs `true` with positive probability for it, on the control setup at the fixture HMAC, with no premise. Through the accepted model bridge it suffices that the endpoint decision is `true` on every supported run of the maintained clock model; the original pre-Build event and the decoded witness come from the Decode module, and this module shows that the witness is initially fresh. The read history holds at most the late read. If that read returns a chain, it is `next(initialFirst(root))` for the root of the Server token that session 0 held in the frozen pre-Build source objects, which is the witness root, and that value is not one of the four blocked values at the fixture HMAC (accepted `fresh_next_read`). Three accepted run invariants compute the read without any new assumption. Root: the challenge's Build installs peer 1 and records, in the source tape's lineage shadow, a Server birth whose root is the root of the token it moved (`RootServerBirth.callback`); Finish keeps every Server-peer root (`RootServerFrame.source_finish`) and a live read does not touch the tape. Position: the maintained recorded-world invariant (`InitialLineageExecution.initialized`) places every Server peer kernel's send chain at its send counter along the first initial half of its recorded root. Counter: every Server peer's send counter is at least one (birth-floor receipts) and at most one, because no callback of this run is a send (send-counter ceiling receipts); both bounds start from the empty startup world.

The module also re-exports the two negative controls `kem_read_zero` and `token_read_zero` (an early read of the KEM secret or of the token root gives probability zero) and `positive_lor`, the endpoint theorem instantiated for the positive adversary with every premise discharged. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (material platform allocator ed credential)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (cryptography localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalCrypto originalLocal originalGenerators)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (beaconStandard serverStandard objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureTag fixtureHmac)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture (Packet Ready controlBudget)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel (State start modelRun)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix (nativeOf Created Bundled Registered)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun (Pending Tail)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode (fixtureSrc)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty)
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
local notation "handler" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler (controlConfiguration fixtureHmac)
local notation "logged" => RegistrationNativePlatformPublicAdapterLoggedJoint.handler (controlConfiguration fixtureHmac)
local notation "app" => RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application

variable {n : Nat}

/-- Send counters of the native World: every Server peer is at least at its birth counter one, and every Server peer and established Beacon is at most at one. -/
def Bounded {ready : Ready (n := n)} (state : State ready) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.Invariant (controlConfiguration fixtureHmac)
    ready.initial.created ready.initial.credential state.1.1.1 ∧
  RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration.Invariant (controlConfiguration fixtureHmac)
    ready.initial.created ready.initial.credential 1 state.1.1.1

/-- The startup World has no kernel at all, so both counter bounds hold. -/
theorem start_bounded (packet : Packet (n := n)) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) :
    Bounded (start packet ready returned) := by
  have covered := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInitialization.world _
    (controlConfiguration fixtureHmac).generator (controlConfiguration fixtureHmac).view (controlConfiguration fixtureHmac).views
    objects ensureInit (serverEd fixtureHmac) (controlConfiguration fixtureHmac).mlGeneration (controlConfiguration fixtureHmac).edGetter
    (controlConfiguration fixtureHmac).mlGetter () 0 0#u64 () packet ready returned
  refine ⟨?_, ?_, ?_⟩
  · intro server present key peer selected
    obtain ⟨origin, impossible⟩ := covered.1.1 server present key peer selected
    change none = some origin at impossible
    cases impossible
  · intro server present key peer selected
    obtain ⟨origin, impossible⟩ := covered.1.1 server present key peer selected
    change none = some origin at impossible
    cases impossible
  · intro owner shell kernel phase
    obtain ⟨origin, impossible⟩ := covered.1.2 owner shell kernel phase
    change none = some origin at impossible
    cases impossible

/-- A supported logged callback that is not a send keeps both counter bounds. -/
theorem logged_bounded {ready : Ready (n := n)} (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (quiet : RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration.lowCost query = 0)
    (before : State ready) (prior : Bounded before)
    (actual : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query ×
      RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (controlConfiguration fixtureHmac)
        ready.initial.created ready.initial.credential)
    (supported : actual ∈ support ((logged ready.initial.created ready.initial.credential query).run before.1.1.1)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.Invariant (controlConfiguration fixtureHmac)
      ready.initial.created ready.initial.credential actual.2 ∧
    RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration.Invariant (controlConfiguration fixtureHmac)
      ready.initial.created ready.initial.credential 1 actual.2 := by
  refine ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorRegistration.query (controlConfiguration fixtureHmac)
    ready.initial.created ready.initial.credential query before.1.1.1 actual.2 actual.1 prior.1 supported, ?_⟩
  have raised := RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration.query (controlConfiguration fixtureHmac)
    ready.initial.created ready.initial.credential query before.1.1.1 actual.2 actual.1 1 le_rfl prior.2 supported
  rw [quiet] at raised
  exact raised

/-- A public registration callback that is not a send keeps both counter bounds on the clock model. -/
theorem ordinary_bounded (ready : Ready (n := n)) (bit : Bool) (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (quiet : RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration.lowCost (.inl (.inr command)) = 0)
    (before : State ready) (prior : Bounded before)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source) (KemSK := Unit)).Range
        (.inl (.inl (.inr command))) × State ready)
    (called : result ∈ support ((handler ready.initial.created ready.initial.credential bit (.inl (.inl (.inr command)))).run before)) :
    Bounded result.2 := by
  obtain ⟨-, -, -, -, -, actual, supported, carrier⟩ :=
    RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.ordinary_trace ready bit command before result called
  have kept := logged_bounded _ quiet before prior actual supported
  unfold Bounded
  rw [carrier]
  exact kept

/-- The challenge on session 0 after Accept keeps both counter bounds, and its Build records, for the new Server peer 1, a Server birth whose root is the root of the token that session 0 held in the frozen source objects. -/
theorem challenge_root (ready : Ready (n := n)) (bit : Bool) (accepted : State ready) (registered : Registered accepted)
    (owned : ready.initial.credential = credential) (prior : Bounded accepted)
    (challenged : Option PqxdhServerRegistrationPublication.Response × State ready)
    (challengeCall : challenged ∈ support ((handler ready.initial.created ready.initial.credential bit
      (.inl (.inr (.build 0 app app)))).run accepted)) :
    Bounded challenged.2 ∧
    ∃ token origin, (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.sourceObjects (controlConfiguration fixtureHmac)
        ready.initial.created ready.initial.credential accepted.1.1.1).tokens 0 = some token ∧
      origin.birth.root = token.registration.agreement.root ∧
      (∃ initial hashed, origin.birth = .server initial hashed) ∧
      (scan challenged.2.1.1.1.2 empty).roots (.serverPeer 1#u64) = some origin := by
  have registeredCopy := registered
  obtain ⟨⟨token, live, pinned, binding⟩, counter, matching, ⟨selected, found, vacant⟩, chosen, -, -⟩ := registeredCopy
  obtain ⟨⟨encoded, reply⟩, -⟩ :=
    RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.challenge_reg ready bit accepted owned token
      live pinned binding counter matching selected found vacant chosen challenged challengeCall
  have allowedChallenge : !accepted.1.1.2.1.selected.isSome ∧
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible app app := by
    rw [chosen]
    exact ⟨rfl, RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application_admissible⟩
  obtain ⟨actual, supported, value, base, -, -, -, -⟩ :=
    RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.challenge_step (controlConfiguration fixtureHmac)
      ready.initial.created ready.initial.credential bit 0 _ _ accepted allowedChallenge challenged challengeCall
  have selectedBuild : actual ∈ support ((logged ready.initial.created ready.initial.credential
      (.inl (.inr (.build 0 (some app))))).run accepted.1.1.1) := by
    cases bit <;> exact supported
  have actualReply : actual.1 = some ⟨encoded, 1#u64⟩ := value.symm.trans reply
  have kept := logged_bounded (.inl (.inr (.build 0 (some app)))) rfl accepted prior actual selectedBuild
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source (controlConfiguration fixtureHmac)
    ready.initial.created ready.initial.credential (.inl (.inr (.build 0 (some app)))) accepted.1.1.1 actual.2 actual.1 selectedBuild
  rw [actualReply] at called
  obtain ⟨moved, origin, present, root, assigned, -, kind⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerBirth.callback (controlConfiguration fixtureHmac) ready.initial.created
      _ 0 (some app) ⟨encoded, 1#u64⟩ _ _ empty called
  refine ⟨?_, moved, origin, present, root, kind, ?_⟩
  · unfold Bounded
    rw [base]
    exact kept
  · rw [base]
    have slot := congrFun assigned (.serverPeer 1#u64)
    rw [Function.update_self] at slot
    exact slot

/-- Finish keeps both counter bounds and the recorded root of every Server peer. -/
theorem finish_root (ready : Ready (n := n)) (bit : Bool) (after : State ready) (prior : Bounded after) (owner : Nat) (raw : Slice U8)
    (finished : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source) (KemSK := Unit)).Range
        (.inl (.inl (.inr (.finish owner raw)))) × State ready)
    (finishCall : finished ∈ support ((handler ready.initial.created ready.initial.credential bit
      (.inl (.inl (.inr (.finish owner raw))))).run after)) :
    Bounded finished.2 ∧
      (scan finished.2.1.1.1.2 empty).roots (.serverPeer 1#u64) = (scan after.1.1.1.2 empty).roots (.serverPeer 1#u64) := by
  obtain ⟨-, -, -, -, -, actual, supported, carrier⟩ :=
    RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.ordinary_trace ready bit (.finish owner raw) after finished finishCall
  refine ⟨ordinary_bounded ready bit (.finish owner raw) rfl after prior finished finishCall, ?_⟩
  have called := RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport.query_source (controlConfiguration fixtureHmac)
    ready.initial.created ready.initial.credential (.inl (.inr (.finish owner raw))) after.1.1.1 actual.2 actual.1 supported
  have kept := RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerFrame.source_finish (controlConfiguration fixtureHmac)
    ready.initial.created _ owner raw actual.1 _ _ empty 1#u64 called
  rw [carrier]
  exact kept

/-- A Server peer kernel positioned at a Server birth with send counter one holds the send chain `next(initialFirst(root))`. -/
theorem positioned_next (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
    (kind : ∃ initial hashed, origin.birth = .server initial hashed) (kernel : ratchet.concrete.ConcreteRatchetKernel)
    (positioned : RawCtxPositionedOwner.Positioned fixtureSrc.crypto
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins fixtureSrc origin.birth).1
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins fixtureSrc origin.birth).2 kernel)
    (one : kernel.refined.control.send_sequence.val = 1) :
    kernel.refined.send_chain = RawCtxSourceChainHandles.chainOf fixtureSrc id (.next (.initialFirst (.root origin.birth.root))) := by
  obtain ⟨initial, hashed, birth⟩ := kind
  have chains := (RawCtxPositionedOwner.positioned_chains fixtureSrc.crypto _ _ kernel positioned).1
  have handle := RawCtxSourceLineagePositions.chain_position fixtureSrc id (.initialFirst (.root origin.birth.root)) 1
  rw [one] at chains
  have first : (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins fixtureSrc origin.birth).1 =
      RawCtxSourceChainHandles.chainOf fixtureSrc id (.initialFirst (.root origin.birth.root)) := by
    rw [birth]
    rfl
  rw [first] at chains
  exact chains.trans handle.symm

/-- On every supported run of the positive adversary, every witness the decoder returns on the final state is initially fresh for the final read history: the history is empty except possibly for the late read, which returns nothing or `next(initialFirst(root))` of the witness root. -/
theorem late_fresh (bit : Bool) (packet : Packet (n := n)) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Bool × State ready)
    (supported : result ∈ support (modelRun RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.positiveAdversary
      bit packet ready returned))
    (w : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Witness controlBudget)
    (found : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode fixtureSrc
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) controlBudget
      result.2.1.1.2.1 result.2.2
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.basePhysical (controlConfiguration fixtureHmac)
        ready.initial.created ready.initial.credential result.2.1.1.1).backend.2.2 = some w) :
    RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.InitialFresh w result.2.1.2.1 := by
  obtain ⟨owned, edPin, mlPin, keyId, raw, fits, made, bundled, accepted, challenged, createCall, -, -, bundleCall,
    -, -, acceptCall, registered, -, challengeCall, tail⟩ :=
    RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.schedule _ bit packet ready returned result supported
  have bounded := ordinary_bounded ready bit _ rfl _ (ordinary_bounded ready bit _ rfl _
    (ordinary_bounded ready bit _ rfl _ (start_bounded packet ready returned) _ createCall) _ bundleCall) _ acceptCall
  obtain ⟨challengedBounded, token, origin, present, root, kind, rootsChallenged⟩ :=
    challenge_root ready bit accepted registered owned bounded challenged challengeCall
  have registeredCopy := registered
  obtain ⟨⟨session0, live, pinned, binding⟩, counter, matching, ⟨selected, found0, vacant⟩, chosen, -, empty0⟩ := registeredCopy
  obtain ⟨-, selectedSet, -, -, observed, -⟩ :=
    RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.challenge_reg ready bit accepted owned session0
      live pinned binding counter matching selected found0 vacant chosen challenged challengeCall
  have finalSelected := (RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.tail_selected
    ready bit _ _ _ _ tail).trans selectedSet
  obtain ⟨decoded⟩ := RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode_receipt _ _ _ _ _ _ w found
  have dispatchEq := Option.some.inj (decoded.selected.symm.trans finalSelected)
  have tokenZero : w.token = 0 := by
    rw [decoded.session, dispatchEq]
  have tokenEq : decoded.token = token := by
    have stored := decoded.present
    rw [dispatchEq, tokenZero] at stored
    exact Option.some.inj (stored.symm.trans present)
  have rootEq : w.root = origin.birth.root := by
    rw [decoded.root, tokenEq, root]
  have challengedEmpty : challenged.2.1.2.1.observations = [] := observed.trans empty0
  rcases tail with same | ⟨response, responseFits, finished, -, finishCall, value, readCall⟩
  · rw [same]
    exact RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.fresh_empty w _ challengedEmpty
  · obtain ⟨finishedBounded, rootsFinished⟩ := finish_root ready bit challenged.2 challengedBounded 0 _ finished finishCall
    obtain ⟨-, -, -, -, ticked, -⟩ :=
      RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.ordinary_trace ready bit _ challenged.2 finished finishCall
    obtain ⟨-, base, history, -⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.read_step
      (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential bit _ finished.2 _ readCall
    have finishedFresh : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.InitialFresh w finished.2.1.2.1 := by
      rw [ticked, RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.fresh_tick]
      exact RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.fresh_empty w _ challengedEmpty
    rw [history]
    cases kernelAt : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel (.serverPeer 1#u64) (nativeOf finished.2) with
    | none =>
      have nothing : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read ready.initial.created ready.initial.credential
          (.sendChain (.serverPeer 1#u64)) (nativeOf finished.2) = none := by
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, kernelAt, Option.map_none]
      rw [nothing, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.initialFresh_rejected]
      exact finishedFresh
    | some kernel =>
      have chain : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read ready.initial.created ready.initial.credential
          (.sendChain (.serverPeer 1#u64)) (nativeOf finished.2) = some (.chain kernel.refined.send_chain) := by
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, kernelAt, Option.map_some]
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at kernelAt
      obtain ⟨server, serverAt, peer, peerAt, peerKernel⟩ := kernelAt
      have recorded := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLineageExecution.initialized
        (controlConfiguration fixtureHmac) objects ensureInit (serverEd fixtureHmac) 0 0#u64 () () packet ready returned bit _ result supported
      have nativeEq : nativeOf result.2 = nativeOf finished.2 := congrArg (fun current => current.1.1.1.1.1) base
      have logEq : result.2.1.1.1.2 = finished.2.1.1.1.2 := congrArg (fun current => current.1.2) base
      have rootsFinal : (scan result.2.1.1.1.2 empty).roots (.serverPeer 1#u64) = some origin := by
        rw [logEq, rootsFinished, rootsChallenged]
      have serverFinal : (nativeOf result.2).server.world.world.1.server = some server := by
        rw [nativeEq]
        exact serverAt
      have positions := recorded.2.1 server serverFinal 1#u64 peer peerAt
      have originsEq : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.origins fixtureSrc
          (scan result.2.1.1.1.2 empty) (.serverPeer 1#u64) =
          RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins fixtureSrc origin.birth := by
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.origins, rootsFinal]
      have positioned : RawCtxPositionedOwner.Positioned fixtureSrc.crypto
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins fixtureSrc origin.birth).1
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins fixtureSrc origin.birth).2 peer.kernel := by
        rw [← originsEq]
        exact positions
      have floor := finishedBounded.1 server serverAt 1#u64 peer peerAt
      have ceiling := finishedBounded.2.1 server serverAt 1#u64 peer peerAt
      have one : peer.kernel.refined.control.send_sequence.val = 1 := by omega
      have next := positioned_next origin kind peer.kernel positioned one
      rw [peerKernel] at next
      rw [chain, next, ← rootEq]
      rw [RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.fresh_next_read w decoded.blocked]
      exact finishedFresh

/-- On every supported run of the positive adversary on the clock model, the endpoint's decision is `true`. -/
theorem positive_decision (bit : Bool) (packet : Packet (n := n)) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Bool × State ready)
    (supported : result ∈ support (modelRun RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.positiveAdversary
      bit packet ready returned)) :
    RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.modelDecision ready controlBudget result.2 = true := by
  obtain ⟨original, w, found⟩ :=
    RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.positive_found bit packet ready returned result supported
  exact RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.decision_true ready controlBudget result.2
    original w found (late_fresh bit packet ready returned result supported w found)

/-- Run-level positive control: the endpoint eligibility game on the control setup outputs `true` with positive probability for the adversary that registers honestly, challenges session 0, finishes Beacon 0 and then reads the Server peer's send chain. -/
theorem eligible_positive :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterForwardSecrecy.initialEligibleGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 ()
      controlBudget RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.positiveAdversary).run' ()] {true} :=
  RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.eligible_pos_of_model _ controlBudget positive_decision

/-- KEM-negative control (re-exported): an early read of the first Beacon's KEM secret gives eligibility probability zero. -/
theorem kem_read_zero :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    𝒟[(RegistrationNativePlatformPublicAdapterForwardSecrecy.initialEligibleGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 ()
      controlBudget RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.kemAdversary).run' ()] {true} = 0 :=
  RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative.kem_read_zero

/-- Token-negative control (re-exported): an early read of the accepted session's Server token root gives eligibility probability zero. -/
theorem token_read_zero :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    𝒟[(RegistrationNativePlatformPublicAdapterForwardSecrecy.initialEligibleGame (n := n) (controlConfiguration fixtureHmac) 0 0#u64 ()
      controlBudget RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.tokenAdversary).run' ()] {true} = 0 :=
  RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNegative.token_read_zero

/-- The endpoint theorem `initial_payload_lor` instantiated at the control setup for the positive adversary, with every premise discharged (re-exported). -/
theorem positive_lor (guess : RegistrationNativeExperiment.Public → Bool → Bool)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery) :
    RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.Pair (n := n)
      RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.positiveAdversary controlBudget guess fallback :=
  RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.positive_lor guess fallback

/-! ### Value guards -/

#guard_full_output_values eligible_positive includes [
  RegistrationNativePlatformPublicAdapterForwardSecrecy.initialEligibleGame,
  RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.positiveAdversary,
  RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel.eligible_pos_of_model, positive_decision]

#guard_full_output_values positive_lor includes [
  RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor,
  RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client_lor]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive

-- dependency guards

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.Bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.Bounded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.start_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.start_bounded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.logged_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.logged_bounded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.ordinary_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.ordinary_bounded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.challenge_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.challenge_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.finish_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.finish_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.positioned_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.positioned_next

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.late_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.late_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.positive_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.positive_decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.eligible_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.eligible_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.kem_read_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.kem_read_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.token_read_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.token_read_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.positive_lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositive.positive_lor
