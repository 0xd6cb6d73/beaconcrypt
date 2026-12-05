-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Non-vacuity controls of the live forward-secrecy theorem on the honest fixture run (F-WP37b). The forward-secrecy endpoint bounds the advantage of the live record game, whose event is eligibility: the public filter accepts, the secrecy ledger recorded exactly one Test, the private witness of the tested record exists and names a target, and that target is fresh (no live read returned a blocked value or a structurally forbidden secret). A bound on an event that never happens would say nothing, so this module shows that the event does happen on an honest run with a permitted read, and that it fails on the same run family exactly when a read discloses something the theorem must exclude.

The run is the actual source execution of the record reachability fixture: a full honest registration, a warm-up send and the Test at a non-first record (Beacon to Server: the Beacon's sequence 2; Server to Beacon: the Server peer's sequence 3), executed by the root/test-instrumented record handler from every actual physical initialization packet, with the complete chronological read history.

- Witness existence (`witness_some`, `single_test`, every toy KEM tag and every HMAC, any read schedule): on every supported outcome the concrete witness with the final game's arguments is some `w` with the fixture target `(0, 0)` in the tested direction at the tested depth, and the ledger has exactly one Test, for the tested handle. This closes the main vacuity channel (a witness that is never present).
- Positive controls (`later_read_eligible`, `eligible_positive_b2s`, `eligible_positive_s2b`): with one read of the sender's send chain after the Test, every supported outcome satisfies the eligibility event, the read returned the descendant chain one position after the tested depth and that chain is not blocked, so the literal final-endpoint game outputs `true` with positive probability.
- Ancestor negative controls (`ancestor_read_ineligible`, `ancestor_zero_b2s`, `ancestor_zero_s2b`, every toy KEM tag and every HMAC at run level): adding a read of the sender's send chain right after Finish returns a blocked ancestor of the tested chain; the target is not fresh and the game outputs `true` with probability zero.
- Retained-key negative controls (`retained_key_ineligible`, `retained_zero_b2s`, `retained_zero_s2b`, every toy KEM tag and every HMAC at run level): extending the same run after the unchanged Test by one more send of the tested sender, the opposite role's actual raw receive of exactly that ciphertext and a read of the receiver's skipped-key slot at the tested position returns the retained tested message key; the target is not fresh and the game outputs `true` with probability zero.

The positive controls are stated at the fixed control primitives (the accepted F-WP37 byte-counter HMAC and toy KEM tag), and the games are the final-endpoint games at those primitives. The reason is that the event depends on the primitives: under a degenerate HMAC, for example a constant one, every later chain value equals the blocked tested chain, so the later read itself discloses a blocked value and the event is empty. That is expected and not a defect. A positive control is an existence statement and needs only one instantiation, and the fixture's binding notes name the control primitives as its primitives. The witness and the run-level negative controls hold for every HMAC. The forward-secrecy endpoint statement is unchanged by this module; nothing here is a premise of it. Each theorem below restates the underlying control with a short proof by it. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (testHandle)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureTag fixtureHmac fixtureBudget testPosition
  testedDepth target sender receiver laterReads ancestorReads game)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
variable {n : Nat}
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup

private abbrev Packet (sharedTag : RootOutput) (hmac : HmacSha512) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
    (taggedSetup sharedTag hmac) (Tagged sharedTag hmac).generator (Tagged sharedTag hmac).view () 0 0#u64 ())}
private abbrev Ready := AdapterServerConstructorInitialized.Ready n Unit Unit control
private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request
private abbrev History := RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit
private abbrev Value := Option RawCtxSourceSend.Encrypted
private abbrev RootState (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) (Tagged sharedTag hmac) created owned

/-- Witness existence on the honest fixture run (every toy KEM tag, every HMAC, every read schedule, both directions). On every supported outcome of the instrumented fixture run with the Test at the tested position, the run's snapshot list is one snapshot whose selected source kernel and recorded origin are `current` and `origin`, the tested sender's chain at the snapshot is the chain of the tested send of the recorded birth, and for every read history the concrete witness with the final game's arguments is some `w` with the fixture target, Beacon owner 0, session token list `[0]`, and as blocked values the lineage of the tested send of that birth at the tested depth. -/
theorem witness_some (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (reads : List (Nat × Request))
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds
      d (testPosition d) reads packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged sharedTag hmac)
        ready.initial.created ready.initial.credential)
      (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
      (current : ratchet.concrete.ConcreteRatchetKernel),
      result.2.2.2 = [snapshot] ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected (Tagged sharedTag hmac) ready.initial.created
        ready.initial.credential snapshot = some (origin, current) ∧
      current.refined.send_chain = RawCtxSourceChainHandles.chainOf (taggedSetup sharedTag hmac).source id
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (testedDepth d)) ∧
      ∀ h : History, ∃ w, RegistrationNativePlatformPublicAdapterLiveFsWitness.witness (Tagged sharedTag hmac) ready.initial.created
          ready.initial.credential fixtureBudget (result.1, result.2.1) result.2.2 h = some w ∧
        w.target = target d ∧ w.owner = 0 ∧ w.tokens = [0] ∧
        w.blocked = RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked (taggedSetup sharedTag hmac).source origin.birth
          (testedDepth d) :=
  RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.witness_some sharedTag hmac bounds d reads packet ready
    returned result supported

/-- Single Test on the honest fixture run (every toy KEM tag, every HMAC, every read schedule, both directions): on every supported outcome the secrecy ledger recorded exactly one Test, and its first handle is the tested handle. -/
theorem single_test (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (reads : List (Nat × Request))
    (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac bounds
      d (testPosition d) reads packet ready returned)) :
    RegistrationNativePlatformPublicAdapterLiveFsEvents.SingleTest result.2.1 ∧
      result.2.1.ledger.test.map PqxdhDeploymentSecrecy.TestState.first = some (testHandle d) :=
  RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsWitness.single_test sharedTag hmac bounds d reads packet ready
    returned result supported

/-- Later-read eligibility (positive control, run level, at the fixture primitives, both directions). On every supported outcome of the honest fixture run with one read of the sender's send chain after the Test, the run's single snapshot selects a recorded origin; the concrete witness with the final game's arguments and the run's full read history is some `w` naming the fixture target, whose blocked values are the lineage of the tested send of that origin's birth; the read history consists of exactly one observation, the sender's send-chain read returning the descendant chain one position after the tested depth of that birth; this chain is not blocked by `w`; and the eligibility event that the final record game evaluates (accept-all filter, fixture target) holds. -/
theorem later_read_eligible (bounds : PqxdhDeploymentInterface.FreshBounds) (d : Direction)
    (packet : Packet (n := n) fixtureTag fixtureHmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) fixtureTag fixtureHmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun fixtureTag fixtureHmac
      bounds d (testPosition d) (laterReads d) packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureTag fixtureHmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureTag fixtureHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
    ∃ (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) (Tagged fixtureTag fixtureHmac)
        ready.initial.created ready.initial.credential)
      (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
      (current : ratchet.concrete.ConcreteRatchetKernel)
      (w : RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness fixtureBudget) (position : Nat),
      result.2.2.2 = [snapshot] ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected (Tagged fixtureTag fixtureHmac) ready.initial.created
        ready.initial.credential snapshot = some (origin, current) ∧
      RegistrationNativePlatformPublicAdapterLiveFsWitness.witness (Tagged fixtureTag fixtureHmac) ready.initial.created
          ready.initial.credential fixtureBudget (result.1, result.2.1) result.2.2
          (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged fixtureTag fixtureHmac) ready.initial.created
            ready.initial.credential result.2.2) = some w ∧
      w.target = target d ∧
      w.blocked = RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked
        RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.fixtureSource origin.birth (testedDepth d) ∧
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged fixtureTag fixtureHmac) ready.initial.created
          ready.initial.credential result.2.2).observations =
        [(position, .sendChain (sender d), some (.chain (RawCtxSourceChainHandles.chainOf
          RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.fixtureSource id
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (testedDepth d + 1)))))] ∧
      RawCtxSourceChainHandles.chainOf RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsBytes.fixtureSource id
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth (testedDepth d + 1)) ∉ w.blocked ∧
      RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt
        (RegistrationNativePlatformPublicAdapterLiveFsWitness.witness (Tagged fixtureTag fixtureHmac) ready.initial.created
          ready.initial.credential fixtureBudget) (fun _ => true) (target d) (result.1, result.2.1) result.2.2
        (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged fixtureTag fixtureHmac) ready.initial.created
          ready.initial.credential result.2.2) = true :=
  RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.later_read_eligible bounds d packet ready returned result
    supported

/-- Positive control, Beacon to Server, at the fixture primitives: the literal final-endpoint record game (eligibility mode, fixture budget, accept-all filter, constant guess) on the honest fixture run with the Test at the Beacon's sequence 2 and one later read of the Beacon 0 send chain outputs `true` with positive probability. -/
theorem eligible_positive_b2s (bounds : PqxdhDeploymentInterface.FreshBounds) :
    0 < 𝒟[game (n := n) bounds .beaconToServer (laterReads .beaconToServer)] {true} :=
  RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.eligible_positive_b2s bounds

/-- Positive control, Server to Beacon, at the fixture primitives: the literal final-endpoint record game (eligibility mode, fixture budget, accept-all filter, constant guess) on the honest fixture run with the Test at the Server peer's sequence 3 and one later read of the Server peer 1 send chain outputs `true` with positive probability. -/
theorem eligible_positive_s2b (bounds : PqxdhDeploymentInterface.FreshBounds) :
    0 < 𝒟[game (n := n) bounds .serverToBeacon (laterReads .serverToBeacon)] {true} :=
  RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.eligible_positive_s2b bounds

/-- Ancestor-read negative control, run level (every toy KEM tag, every HMAC, both directions). On every supported outcome of the honest fixture run with a read of the sender's send chain right after Finish followed by the later read after the Test, the concrete witness with the final game's arguments and the run's full read history is some `w` naming the fixture target, some recorded observation is a send-chain read of the sender that returned a chain blocked by `w`, and the target is not fresh. -/
theorem ancestor_read_ineligible (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Value × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSource.highRun sharedTag hmac
      bounds d (testPosition d) (ancestorReads d) packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ (w : RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness fixtureBudget),
      RegistrationNativePlatformPublicAdapterLiveFsWitness.witness (Tagged sharedTag hmac) ready.initial.created
          ready.initial.credential fixtureBudget (result.1, result.2.1) result.2.2
          (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
            ready.initial.credential result.2.2) = some w ∧
        w.target = target d ∧
        (∃ (position : Nat) (chain : ratchet.RatchetChain),
          (position, .sendChain (sender d), some (.chain chain)) ∈
            (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
              ready.initial.credential result.2.2).observations ∧
          chain ∈ w.blocked) ∧
        ¬ RegistrationNativePlatformPublicAdapterLiveFsEvents.Fresh w
          (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
            ready.initial.credential result.2.2) :=
  RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.ancestor_read_ineligible sharedTag hmac bounds d packet
    ready returned result supported

/-- Ancestor-read negative control, Beacon to Server: the literal final-endpoint record game on the honest fixture run with the Test at sequence 2 and a read of the Beacon 0 send chain right after Finish (followed by the later read) outputs `true` with probability zero. -/
theorem ancestor_zero_b2s (bounds : PqxdhDeploymentInterface.FreshBounds) :
    𝒟[game (n := n) bounds .beaconToServer (ancestorReads .beaconToServer)] {true} = 0 :=
  RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.ancestor_zero_b2s bounds

/-- Ancestor-read negative control, Server to Beacon: the literal final-endpoint record game on the honest fixture run with the Test at sequence 3 and a read of the Server peer 1 send chain right after Finish (followed by the later read) outputs `true` with probability zero. -/
theorem ancestor_zero_s2b (bounds : PqxdhDeploymentInterface.FreshBounds) :
    𝒟[game (n := n) bounds .serverToBeacon (ancestorReads .serverToBeacon)] {true} = 0 :=
  RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.ancestor_zero_s2b bounds

/-- Retained-key negative control, run level (every toy KEM tag, every HMAC, both directions). On every supported outcome of the honest fixture run extended after the unchanged Test by one more send of the tested sender, the opposite role's actual raw receive of exactly the returned ciphertext and a read of the receiver's skipped-key slot at the tested position, the concrete witness with the final game's arguments exists and names the fixture target, the last read-history observation is that skipped-key read returning retained material `v`, the key bytes of `v` are blocked by the witness (they are the tested message key), and the target is not fresh. -/
theorem retained_key_ineligible (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (d : Direction) (packet : Packet (n := n) sharedTag hmac) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Option Bool × RootState (n := n) sharedTag hmac ready.initial.created ready.initial.credential)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedRun
      sharedTag hmac bounds d packet ready returned)) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∃ (w : RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness fixtureBudget) (v : ratchet.RatchetMaterial),
      RegistrationNativePlatformPublicAdapterLiveFsWitness.witness (Tagged sharedTag hmac) ready.initial.created
          ready.initial.credential fixtureBudget (result.1, result.2.1) result.2.2
          (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
            ready.initial.credential result.2.2) = some w ∧
        w.target = target d ∧
        (∃ position, (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
            ready.initial.credential result.2.2).observations.getLast? =
          some (position, .skipped (receiver d) (testPosition d), some (.material v))) ∧
        (⟨v.key.bytes⟩ : ratchet.RatchetChain) ∈ w.blocked ∧
        ¬ RegistrationNativePlatformPublicAdapterLiveFsEvents.Fresh w
          (RegistrationNativePlatformPublicAdapterLiveFsWitness.history (Tagged sharedTag hmac) ready.initial.created
            ready.initial.credential result.2.2) :=
  RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained.retained_key_ineligible sharedTag hmac bounds d packet
    ready returned result supported

/-- Retained-key negative control, Beacon to Server: the literal final-endpoint record game (eligibility mode, fixture primitives and budget, accept-all filter, constant guess) on the retained-key continuation adversary (Test at sequence 2, Beacon send 3, Server raw receive, read of the Server peer 1 skipped slot 2) outputs `true` with probability zero. -/
theorem retained_zero_b2s (bounds : PqxdhDeploymentInterface.FreshBounds) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedGame (n := n) bounds .beaconToServer]
      {true} = 0 :=
  RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained.retained_zero_b2s bounds

/-- Retained-key negative control, Server to Beacon: the literal final-endpoint record game (eligibility mode, fixture primitives and budget, accept-all filter, constant guess) on the retained-key continuation adversary (Test at sequence 3, Server send 4, Beacon raw receive, read of the Beacon 0 skipped slot 3) outputs `true` with probability zero. -/
theorem retained_zero_s2b (bounds : PqxdhDeploymentInterface.FreshBounds) :
    𝒟[RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetainedRun.retainedGame (n := n) bounds .serverToBeacon]
      {true} = 0 :=
  RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsRetained.retained_zero_s2b bounds

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.witness_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.witness_some

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.single_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.single_test

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.later_read_eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.later_read_eligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.eligible_positive_b2s' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.eligible_positive_b2s

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.eligible_positive_s2b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.eligible_positive_s2b

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.ancestor_read_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.ancestor_read_ineligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.ancestor_zero_b2s' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.ancestor_zero_b2s

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.ancestor_zero_s2b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.ancestor_zero_s2b

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.retained_key_ineligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.retained_key_ineligible

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.retained_zero_b2s' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.retained_zero_b2s

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.retained_zero_s2b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.retained_zero_s2b

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability.controlAdversary]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.eligible_positive_b2s includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.later_read_eligible, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game_pos_of_all]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControls.eligible_positive_s2b includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsEligible.later_read_eligible, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture.game_pos_of_all]
